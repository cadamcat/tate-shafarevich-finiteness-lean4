-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.HeckeWeil.Flats.Diag.Plant

/-!
# Evaluate the fast machine in parallel

Each trial guesses one database, scratch, a public accelerator
choice, and local guesses in each lane. Queries and checks priced
in the next file.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Diag

open Scale
open scoped Classical

variable {c : Scale}

/-- All worker inputs for a command. -/
def input (m : c.Cmd) (x : c.Exterior) (z : c.Scratch) : c.Tick → c.Input :=
  fun t => (m.setting t, m.socket x z t)

/-- Command weight. -/
def weight (f : (c.Tick → c.Input) → ℚ) (x : c.Exterior) (m : c.Cmd) : ℚ :=
  2 ^ m.exponent.val * ∑ z, f (input m x z)

set_option maxHeartbeats 4000000 in
/-- Exponent index for combined weights. -/
def addIndex (c : Scale) (a : Signed c.shellExp) (b : Signed c.fastExp) : c.GraphIndex :=
  ⟨a.val + b.val, (Int.natAbs_add_le ..).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 := shellExp c
                                                    let q3 := Int.natAbs b.val
                                                    have q4 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Int.natAbs a.val + q3))
                                                    have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                    let q6 := Oom.V c.S
                                                    have q7 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 296) (Int.negSucc 295) rfl
                                                    let q8 := Oom.V c.dp
                                                    have q9 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                    let q10 := Oom.V c.dT
                                                    have q11 := Oom.fuse_right _ _ _ _ _ _ q9 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    let q12 := Oom.V c.h
                                                    have q13 := Oom.fuse_right _ _ _ _ _ _ q11 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    let q14 := Oom.L (Int.natAbs a.val)
                                                    have q15 := Oom.fuse_left _ _ _ _ _ _ q13 q14 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    let q16 := Oom.L (Int.natAbs a.val + q3)
                                                    have q17 := Oom.fuse_cancel _ _ _ _ _ _ q15 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                    have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
                                                    have q20 := Oom.fuse_right _ _ _ _ _ _ q19 (Oom.V c.R) (Int.ofNat 3) (Int.ofNat 1) rfl
                                                    have q21 := Oom.fuse_both _ _ _ _ _ _ q20 q6 (Int.negSucc 295) (Int.negSucc 3) (Int.negSucc 99) rfl
                                                    have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q8 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                    have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q27 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100) (Int.ofNat 99999999999999999999999999999999999999)
                                                    have q28 := Oom.fuse_both _ _ _ _ _ _ q27 (Oom.V c.R) (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                                    have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q6 (Int.negSucc 99) (Int.ofNat 1) rfl
                                                    have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    let q32 := Oom.V (shield 1000000000000000000 * c.R0)
                                                    have q34 := fun (q31 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q32 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R_lower c)
                                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q32 _ _ _ rfl) q31)
                                                    have q35 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                    have q36 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                    have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q38 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                    have q39 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q38
                                                    have q40 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                    have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                    let q44 := Oom.V (shield 1000000000000000000 * c.M)
                                                    have q46 := fun (q43 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q44 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R0_lower c)
                                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q44 _ _ _ rfl) q43)
                                                    have q47 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                    have q51 := fun (q49 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                      Oom.Laws.V_le _ _ (M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q49)
                                                    have q52 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                    have q53 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q52)
                                                    have q54 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                    have q56 := Oom.fuse_pos _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q53
                                                    have q57 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                    have q60 := Oom.fuse_neg _ _ _ _ _ _ q59 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q56
                                                    have q61 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q51 q60)
                                                    have q62 := Oom.fuse_pos _ _ _ _ _ _ q48 rfl rfl rfl true _ Oom.miss_zero q61
                                                    have q63 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                    have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 q44 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q65 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                    have q66 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q65
                                                    have q67 := Oom.fuse_neg _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q62
                                                    have q68 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q44 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q67
                                                    have q69 := Oom.fuse_cancel _ _ _ _ _ _ q40 q44 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                    have q71 := Oom.fuse_pos _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q68)
                                                    have q72 := Oom.fuse_left _ _ _ _ _ _ q5 q44 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q65
                                                    have q75 := Oom.fuse_neg _ _ _ _ _ _ q74 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q71
                                                    have q76 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q46 q75)
                                                    have q77 := Oom.fuse_pos _ _ _ _ _ _ q42 rfl rfl rfl true _ Oom.miss_zero q76
                                                    have q78 := Oom.fuse_neg _ _ _ _ _ _ q39 rfl rfl rfl false false q77
                                                    have q79 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q32 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q78
                                                    have q80 := Oom.fuse_cancel _ _ _ _ _ _ q40 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                      (Int.ofNat 0) rfl
                                                    have q82 := Oom.fuse_pos _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q79)
                                                    have q83 := Oom.fuse_left _ _ _ _ _ _ q5 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q38
                                                    have q86 := Oom.fuse_neg _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q82
                                                    have q87 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q34 q86)
                                                    have q88 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                    have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q90 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                    have q91 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q90
                                                    have q92 := Oom.fuse_pos _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q87
                                                    let q94 := Oom.V (shield 1000000000000000000 * c.dS)
                                                    have q96 := fun (q93 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q94 Oom.dotZ)))) => Oom.Laws.V_le _ _ (S_lower c)
                                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q94 q6 _ _ rfl) q93)
                                                    have q97 := Oom.fuse_right _ _ _ _ _ _ q5 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                    have q98 := Oom.fuse_left _ _ _ _ _ _ q97 q94 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 q6 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q101 := Oom.fuse_right _ _ _ _ _ _ q35 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                    have q102 := Oom.fuse_left _ _ _ _ _ _ q101 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                    have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 q94 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q107 := fun (q105 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) (Oom.V
                                                      (shield 1000000000000000000 * c.R)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q105)
                                                    have q108 := Oom.fuse_right _ _ _ _ _ _ q5 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                    have q109 := Oom.fuse_left _ _ _ _ _ _ q108 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q110 := Oom.fuse_cancel _ _ _ _ _ _ q109 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q112 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.V c.R) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                    have q113 := Oom.fuse_cancel _ _ _ _ _ _ q112 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q115 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R)) (Oom.dot (Int.negSucc 999999999999999999)
                                                      (Oom.V c.R) Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                    have q116 := Oom.fuse_pos _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q115
                                                    have q117 := Oom.fuse_neg _ _ _ _ _ _ q111 rfl rfl rfl false false q116
                                                    have q118 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q107 q117)
                                                    have q119 := Oom.fuse_cancel _ _ _ _ _ _ q112 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q121 := Oom.fuse_pos _ _ _ _ _ _ q120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q118
                                                    have q122 := Oom.fuse_neg _ _ _ _ _ _ q104 rfl rfl rfl false false q121
                                                    have q123 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q94 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q122
                                                    have q124 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.V c.R) (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                    have q125 := Oom.fuse_cancel _ _ _ _ _ _ q124 q94 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q126 := Oom.fuse_both _ _ _ _ _ _ q125 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q127 := Oom.fuse_pos _ _ _ _ _ _ q126 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q123)
                                                    have q128 := Oom.fuse_neg _ _ _ _ _ _ q100 rfl rfl rfl false false q127
                                                    have q129 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q96 q128)
                                                    have q130 := Oom.fuse_pos _ _ _ _ _ _ q30 rfl rfl rfl true _ q92 q129
                                                    have q131 := Oom.fuse_right _ _ _ _ _ _ q5 (Oom.V c.R) (Int.ofNat 3) (Int.negSucc 2) rfl
                                                    have q132 := Oom.fuse_right _ _ _ _ _ _ q131 q6 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                    have q133 := Oom.fuse_right _ _ _ _ _ _ q132 q8 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                    have q134 := Oom.fuse_right _ _ _ _ _ _ q133 q10 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q135 := Oom.fuse_right _ _ _ _ _ _ q134 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q136 := Oom.fuse_left _ _ _ _ _ _ q135 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 q14 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q139 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.V c.R) (Int.negSucc 2) (Int.ofNat 3) rfl
                                                    have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 q6 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                    have q141 := Oom.fuse_cancel _ _ _ _ _ _ q140 q8 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                    have q142 := Oom.fuse_cancel _ _ _ _ _ _ q141 q10 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q143 := Oom.fuse_cancel _ _ _ _ _ _ q142 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 (Oom.L q2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q146 := Oom.Laws.L_leRow _ _ (Oom.eq_le q2 _ (@Eq.refl ℕ (c.r ^ 3 * c.E :)))
                                                    have q147 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.r ^ 3 * c.E :))
                                                    let q148 := Oom.L (c.r ^ 3 * c.E)
                                                    let q149 := Oom.L (c.r ^ 3)
                                                    let q150 := Oom.L c.E
                                                    have q151 := Oom.fuse_left _ _ _ _ _ _ q135 q150 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q152 := Oom.fuse_left _ _ _ _ _ _ q151 q149 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                    have q153 := Oom.fuse_cancel _ _ _ _ _ _ q152 q148 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q155 := Oom.fuse_left _ _ _ _ _ _ q139 q6 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                    have q156 := Oom.fuse_left _ _ _ _ _ _ q155 q8 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                    have q157 := Oom.fuse_left _ _ _ _ _ _ q156 q10 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q158 := Oom.fuse_left _ _ _ _ _ _ q157 q12 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q159 := Oom.fuse_left _ _ _ _ _ _ q158 q150 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q160 := Oom.fuse_cancel _ _ _ _ _ _ q159 q149 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q162 := Oom.fuse_cancel _ _ _ _ _ _ q40 q6 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                    have q163 := Oom.fuse_cancel _ _ _ _ _ _ q162 q8 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                    have q164 := Oom.fuse_cancel _ _ _ _ _ _ q163 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q165 := Oom.fuse_cancel _ _ _ _ _ _ q164 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 q150 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q168 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                    have q169 := Oom.fuse_right _ _ _ _ _ _ q168 q8 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                    have q170 := Oom.fuse_right _ _ _ _ _ _ q169 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q171 := Oom.fuse_right _ _ _ _ _ _ q170 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    let q172 := Oom.L (c.T * c.P)
                                                    have q173 := Oom.fuse_left _ _ _ _ _ _ q171 q172 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 q150 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    let q177 := Oom.L c.P
                                                    let q178 := Oom.L c.T
                                                    let q180 := Oom.dot (Int.negSucc 0) q172 Oom.dotZ
                                                    have q181 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.T * c.P))
                                                    have q183 := fun (q176 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q172 (Oom.dot (Int.ofNat 1) q177 (Oom.dot (Int.ofNat 1) q178 Oom.dotZ)))))
                                                      (q179 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q180)) => And.left q181 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q172 _ _ _
                                                      (@Oom.Order.step _ _ q178 q177 _ _ rfl) rfl) q176) q179
                                                    have q184 := Oom.fuse_left _ _ _ _ _ _ q170 q178 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q185 := Oom.fuse_right _ _ _ _ _ _ q184 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q186 := Oom.fuse_left _ _ _ _ _ _ q185 q177 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                    have q187 := Oom.fuse_cancel _ _ _ _ _ _ q186 q172 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q189 := Oom.fuse_left _ _ _ _ _ _ q163 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q190 := Oom.fuse_left _ _ _ _ _ _ q189 q178 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                    have q191 := Oom.fuse_cancel _ _ _ _ _ _ q190 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q192 := Oom.fuse_cancel _ _ _ _ _ _ q191 q177 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q194 := Oom.fuse_right _ _ _ _ _ _ q5 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q195 := Oom.fuse_left _ _ _ _ _ _ q194 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q196 := Oom.fuse_cancel _ _ _ _ _ _ q195 q178 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q197 := Oom.fuse_both _ _ _ _ _ _ q196 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q198 := Oom.fuse_cancel _ _ _ _ _ _ q40 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q199 := Oom.fuse_cancel _ _ _ _ _ _ q198 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q200 := Oom.fuse_both _ _ _ _ _ _ q199 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q201 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                                                    have q202 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.ofNat 1) q10 Oom.dotZ)) :) q201
                                                    have q203 := Oom.fuse_pos _ _ _ _ _ _ q200 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q202
                                                    have q204 := Oom.fuse_neg _ _ _ _ _ _ q197 rfl rfl rfl false false q203
                                                    have q205 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q178 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :) _
                                                      (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (T_eq c))) q204
                                                    have q206 := Oom.fuse_cancel _ _ _ _ _ _ q198 q178 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q207 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q208 := Oom.fuse_pos _ _ _ _ _ _ q207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q205)
                                                    let q209 := 2 ^ c.h
                                                    let q210 := Oom.L (q209 * c.h / c.s ^ 4)
                                                    have q211 := Oom.fuse_right _ _ _ _ _ _ q169 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q212 := Oom.fuse_left _ _ _ _ _ _ q211 q210 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                    have q213 := Oom.fuse_cancel _ _ _ _ _ _ q212 q177 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q214 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    let q216 := Oom.L (c.s ^ 4)
                                                    let q217 := Oom.L (q209 * c.h)
                                                    let q219 := Oom.dot (Int.negSucc 0) q210 Oom.dotZ
                                                    have q221 := fun (q215 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q210 (Oom.dot (Int.negSucc 0) q216 (Oom.dot (Int.ofNat 1) q217 Oom.dotZ)))))
                                                      (q218 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q219)) => And.left (@Oom.Laws.L_div_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q210 _ _ _
                                                      (@Oom.Order.step _ _ q217 q216 _ _ rfl) rfl) q215) q218
                                                    have q222 := Oom.fuse_left _ _ _ _ _ _ q211 q217 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q223 := Oom.fuse_left _ _ _ _ _ _ q222 q216 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q224 := Oom.fuse_cancel _ _ _ _ _ _ q223 q210 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q226 := Oom.fuse_left _ _ _ _ _ _ q162 q8 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                    have q227 := Oom.fuse_left _ _ _ _ _ _ q226 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q228 := Oom.fuse_left _ _ _ _ _ _ q227 q217 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                    have q229 := Oom.fuse_cancel _ _ _ _ _ _ q228 q216 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q230 := Oom.fuse_both _ _ _ _ _ _ q229 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q231 := Oom.fuse_cancel _ _ _ _ _ _ q40 q8 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                    have q232 := Oom.fuse_cancel _ _ _ _ _ _ q231 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q233 := Oom.fuse_cancel _ _ _ _ _ _ q232 q217 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    let q236 := Oom.L c.h
                                                    let q238 := Oom.dot (Int.negSucc 0) q217 Oom.dotZ
                                                    have q239 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q209 * c.h))
                                                    have q241 := fun (q235 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q217 (Oom.dot (Int.ofNat 1) q236 (Oom.dot (Int.ofNat 1) (Oom.L q209) Oom.dotZ)))))
                                                      (q237 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q238)) => And.left q239 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q217 _ _ _
                                                      (@Oom.Order.step _ _ _ q236 _ _ rfl) rfl) q235) q237
                                                    have q242 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                    have q243 := Oom.fuse_right _ _ _ _ _ _ q242 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q244 := Oom.fuse_left _ _ _ _ _ _ q243 (Oom.L q209) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q245 := Oom.fuse_left _ _ _ _ _ _ q244 q236 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                    have q246 := Oom.fuse_cancel _ _ _ _ _ _ q245 q217 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q247 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q248 := Oom.fuse_left _ _ _ _ _ _ q231 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q249 := Oom.fuse_left _ _ _ _ _ _ q248 (Oom.L q209) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q250 := Oom.fuse_cancel _ _ _ _ _ _ q249 q236 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q251 := Oom.fuse_both _ _ _ _ _ _ q250 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q252 := Oom.fuse_cancel _ _ _ _ _ _ q40 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q253 := Oom.fuse_cancel _ _ _ _ _ _ q252 (Oom.L q209) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q255 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q209) (Oom.dot (Int.ofNat 1) q12 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _
                                                      (@Eq.refl ℕ q209))
                                                    have q256 := Oom.fuse_pos _ _ _ _ _ _ q254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q255
                                                    have q257 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                                    have q258 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                                                    have q259 := Oom.fuse_right _ _ _ _ _ _ q258 q8 (Int.ofNat 10000) (Int.negSucc 0) rfl
                                                    have q260 := Oom.fuse_left _ _ _ _ _ _ q259 (Oom.L c.p) (Int.ofNat 10000) (Int.ofNat 1) rfl
                                                    let q261 := Oom.L (c.p ^ shield 10000)
                                                    have q262 := Oom.fuse_cancel _ _ _ _ _ _ q260 q261 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q264 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q265 := Oom.fuse_left _ _ _ _ _ _ q264 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q266 := Oom.fuse_cancel _ _ _ _ _ _ q265 (Oom.L c.p) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q267 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q268 := Oom.fuse_cancel _ _ _ _ _ _ q40 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q269 := Oom.fuse_cancel _ _ _ _ _ _ q268 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q271 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                                    have q272 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q8 Oom.dotZ)) :) q271
                                                    have q273 := Oom.fuse_pos _ _ _ _ _ _ q270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q272
                                                    have q274 := Oom.fuse_neg _ _ _ _ _ _ q267 rfl rfl rfl false false q273
                                                    have q275 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.p) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _
                                                      (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (p_eq c))) q274
                                                    have q276 := Oom.fuse_cancel _ _ _ _ _ _ q268 (Oom.L c.p) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q277 := Oom.fuse_both _ _ _ _ _ _ q276 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q278 := Oom.fuse_pos _ _ _ _ _ _ q277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q275)
                                                    have q279 := Oom.fuse_neg _ _ _ _ _ _ q263 rfl rfl rfl false false q278
                                                    have q280 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                                                    have q281 := Oom.fuse_right _ _ _ _ _ _ q280 q6 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                                                    have q282 := Oom.fuse_cancel _ _ _ _ _ _ q281 q8 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                                    have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q284 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
                                                    have q285 := Oom.fuse_right _ _ _ _ _ _ q284 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) rfl
                                                    have q286 := Oom.fuse_cancel _ _ _ _ _ _ q285 q6 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q288 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000)
                                                      (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                    have q289 := Oom.fuse_cancel _ _ _ _ _ _ q288 (Oom.V c.R) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q290 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    have q291 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q290
                                                    have q292 := Oom.fuse_pos _ _ _ _ _ _ q291 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q87
                                                    have q293 := Oom.fuse_pos _ _ _ _ _ _ q287 rfl rfl rfl true _ q292 q129
                                                    have q296 := fun (q294 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) =>
                                                      Oom.Laws.V_le _ _ (dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q8 _ _ rfl) q294)
                                                    have q297 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                    have q298 := Oom.fuse_left _ _ _ _ _ _ q297 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q299 := Oom.fuse_cancel _ _ _ _ _ _ q298 q8 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q301 := Oom.fuse_cancel _ _ _ _ _ _ q40 q6 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                    have q302 := Oom.fuse_cancel _ _ _ _ _ _ q301 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q303 := Oom.fuse_both _ _ _ _ _ _ q302 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q304 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot
                                                      (Int.negSucc 999999999999999999) q6 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                    have q305 := Oom.fuse_pos _ _ _ _ _ _ q303 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q304
                                                    have q306 := Oom.fuse_neg _ _ _ _ _ _ q300 rfl rfl rfl false false q305
                                                    have q307 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q296 q306)
                                                    have q308 := Oom.fuse_pos _ _ _ _ _ _ q283 rfl rfl rfl true _ q293 q307
                                                    have q309 := Oom.fuse_cancel _ _ _ _ _ _ q242 q261 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q310 := Oom.fuse_both _ _ _ _ _ _ q309 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                    have q311 := Oom.fuse_neg _ _ _ _ _ _ q310 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q308
                                                    let q312 := Oom.dot (Int.negSucc 0) q261 Oom.dotZ
                                                    have q313 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q261 (Oom.dot (Int.ofNat 10000) (Oom.L c.p) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                      (Int.negSucc 0) Oom.dotU q312)) _ q257 q279 q311
                                                    have q314 := Oom.fuse_cancel _ _ _ _ _ _ q231 q261 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q315 := Oom.fuse_both _ _ _ _ _ _ q314 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q316 := Oom.fuse_pos _ _ _ _ _ _ q315 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q313)
                                                    have q317 := Oom.fuse_left _ _ _ _ _ _ q242 q261 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q318 := Oom.fuse_cancel _ _ _ _ _ _ q317 q236 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q319 := Oom.fuse_both _ _ _ _ _ _ q318 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q320 := Oom.fuse_neg _ _ _ _ _ _ q319 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q316
                                                    have q321 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q236 (Oom.dot (Int.ofNat 1) q261 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                      (Oom.eq_le _ _ (h_eq c))) q320
                                                    have q322 := Oom.fuse_pos _ _ _ _ _ _ q251 rfl rfl rfl true _ q256 (Oom.FM.Forward.toHolds _ _ q321)
                                                    have q323 := Oom.fuse_neg _ _ _ _ _ _ q247 rfl rfl rfl false false q322
                                                    have q324 := Oom.fuse_left _ _ _ _ _ _ q40 q8 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                    have q325 := Oom.fuse_right _ _ _ _ _ _ q324 q10 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                    have q326 := Oom.fuse_cancel _ _ _ _ _ _ q325 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q327 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q328 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                                                    have q329 := Oom.fuse_both _ _ _ _ _ _ q328 q8 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999)
                                                      (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                                    have q330 := Oom.fuse_cancel _ _ _ _ _ _ q329 q10 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q331 := Oom.fuse_both _ _ _ _ _ _ q330 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q332 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                                                    have q333 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999)
                                                    have q334 := Oom.fuse_right _ _ _ _ _ _ q332 q6 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q333
                                                    have q335 := Oom.fuse_cancel _ _ _ _ _ _ q334 q8 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q337 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000) (Int.ofNat 1)
                                                    have q338 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999)
                                                    have q339 := Oom.fuse_right _ _ _ _ _ _ q337 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999)
                                                      (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999) q338
                                                    have q340 := Oom.fuse_cancel _ _ _ _ _ _ q339 q6 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q342 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000)
                                                      (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                    have q343 := Oom.fuse_cancel _ _ _ _ _ _ q342 (Oom.V c.R) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999)
                                                      (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q344 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    have q345 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q344
                                                    have q346 := Oom.fuse_pos _ _ _ _ _ _ q345 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q87
                                                    have q347 := Oom.fuse_pos _ _ _ _ _ _ q341 rfl rfl rfl true _ q346 q129
                                                    have q348 := Oom.fuse_pos _ _ _ _ _ _ q336 rfl rfl rfl true _ q347 q307
                                                    let q350 := Oom.V (shield 1000000000000000000 * c.dJ)
                                                    have q352 := fun (q349 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) q350 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dT_lower c)
                                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q350 q10 _ _ rfl) q349)
                                                    have q353 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                    have q354 := Oom.fuse_left _ _ _ _ _ _ q353 q350 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q355 := Oom.fuse_cancel _ _ _ _ _ _ q354 q10 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q356 := Oom.fuse_both _ _ _ _ _ _ q355 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q357 := Oom.fuse_right _ _ _ _ _ _ q35 q8 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                    have q358 := Oom.fuse_left _ _ _ _ _ _ q357 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                    have q359 := Oom.fuse_cancel _ _ _ _ _ _ q358 q350 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q360 := Oom.fuse_both _ _ _ _ _ _ q359 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q363 := fun (q361 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V
                                                      (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q361)
                                                    have q364 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                    have q365 := Oom.fuse_left _ _ _ _ _ _ q364 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q366 := Oom.fuse_cancel _ _ _ _ _ _ q365 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q368 := Oom.fuse_cancel _ _ _ _ _ _ q40 q8 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                    have q369 := Oom.fuse_cancel _ _ _ _ _ _ q368 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q370 := Oom.fuse_both _ _ _ _ _ _ q369 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q371 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot
                                                      (Int.negSucc 999999999999999999) q8 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                    have q372 := Oom.fuse_pos _ _ _ _ _ _ q370 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q371
                                                    have q373 := Oom.fuse_neg _ _ _ _ _ _ q367 rfl rfl rfl false false q372
                                                    have q374 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q363 q373)
                                                    have q375 := Oom.fuse_cancel _ _ _ _ _ _ q368 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q376 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q377 := Oom.fuse_pos _ _ _ _ _ _ q376 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q374
                                                    have q378 := Oom.fuse_neg _ _ _ _ _ _ q360 rfl rfl rfl false false q377
                                                    have q379 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q350 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _
                                                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q378
                                                    have q380 := Oom.fuse_cancel _ _ _ _ _ _ q40 q8 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                    have q381 := Oom.fuse_cancel _ _ _ _ _ _ q380 q350 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q383 := Oom.fuse_pos _ _ _ _ _ _ q382 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q379)
                                                    have q384 := Oom.fuse_neg _ _ _ _ _ _ q356 rfl rfl rfl false false q383
                                                    have q385 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q352 q384)
                                                    have q386 := Oom.fuse_pos _ _ _ _ _ _ q331 rfl rfl rfl true _ q348 q385
                                                    have q389 := fun (q387 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dT)) Oom.dotZ)))) =>
                                                      Oom.Laws.V_le _ _ (h_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q12 _ _ rfl) q387)
                                                    have q390 := Oom.fuse_right _ _ _ _ _ _ q5 q10 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                    have q391 := Oom.fuse_left _ _ _ _ _ _ q390 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q392 := Oom.fuse_cancel _ _ _ _ _ _ q391 q12 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q394 := Oom.fuse_cancel _ _ _ _ _ _ q40 q10 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                    have q395 := Oom.fuse_cancel _ _ _ _ _ _ q394 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q396 := Oom.fuse_both _ _ _ _ _ _ q395 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q397 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dT)) (Oom.dot
                                                      (Int.negSucc 999999999999999999) q10 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                    have q398 := Oom.fuse_pos _ _ _ _ _ _ q396 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q397
                                                    have q399 := Oom.fuse_neg _ _ _ _ _ _ q393 rfl rfl rfl false false q398
                                                    have q400 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q389 q399)
                                                    have q401 := Oom.fuse_pos _ _ _ _ _ _ q327 rfl rfl rfl true _ q386 q400
                                                    have q402 := Oom.fuse_cancel _ _ _ _ _ _ q243 q217 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q403 := Oom.fuse_both _ _ _ _ _ _ q402 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q404 := Oom.fuse_neg _ _ _ _ _ _ q403 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q401
                                                    have q405 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q241 q323 q404)
                                                    have q406 := Oom.fuse_pos _ _ _ _ _ _ q234 rfl rfl rfl true _ Oom.miss_zero q405
                                                    have q407 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                    have q408 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                                                    have q409 := Oom.fuse_right _ _ _ _ _ _ q408 q6 (Int.negSucc 3) (Int.ofNat 1) rfl
                                                    let q410 := Oom.L c.s
                                                    have q411 := Oom.fuse_left _ _ _ _ _ _ q409 q410 (Int.negSucc 3) (Int.negSucc 0) rfl
                                                    have q412 := Oom.fuse_cancel _ _ _ _ _ _ q411 q216 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q413 := Oom.fuse_both _ _ _ _ _ _ q412 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q416 := fun (q414 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q410 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                                      (Oom.eq_le _ _ (Oom.eq_bwd _ _ (s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q410 _ _ rfl) q414)
                                                    have q417 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q418 := Oom.fuse_left _ _ _ _ _ _ q417 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 q410 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q421 := Oom.fuse_cancel _ _ _ _ _ _ q40 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q422 := Oom.fuse_cancel _ _ _ _ _ _ q421 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q423 := Oom.fuse_both _ _ _ _ _ _ q422 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q424 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
                                                    have q425 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) q6 Oom.dotZ)) :) q424
                                                    have q426 := Oom.fuse_pos _ _ _ _ _ _ q423 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q425
                                                    have q427 := Oom.fuse_neg _ _ _ _ _ _ q420 rfl rfl rfl false false q426
                                                    have q428 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q416 q427)
                                                    have q429 := Oom.fuse_cancel _ _ _ _ _ _ q421 q410 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q430 := Oom.fuse_both _ _ _ _ _ _ q429 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q431 := Oom.fuse_pos _ _ _ _ _ _ q430 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q428
                                                    have q432 := Oom.fuse_neg _ _ _ _ _ _ q413 rfl rfl rfl false false q431
                                                    have q433 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q216 (Oom.dot (Int.negSucc 3) q410 Oom.dotZ)))) _ q407 q432
                                                    have q434 := Oom.fuse_pos _ _ _ _ _ _ q230 rfl rfl rfl true _ q406 (Oom.FM.Forward.toHolds _ _ q433)
                                                    have q435 := Oom.fuse_neg _ _ _ _ _ _ q225 rfl rfl rfl false false q434
                                                    have q436 := Oom.fuse_left _ _ _ _ _ _ q40 q6 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                    have q437 := Oom.fuse_left _ _ _ _ _ _ q436 q8 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                    have q438 := Oom.fuse_right _ _ _ _ _ _ q437 q10 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                    have q439 := Oom.fuse_cancel _ _ _ _ _ _ q438 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q440 := Oom.fuse_both _ _ _ _ _ _ q439 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                    have q441 := Oom.fuse_left _ _ _ _ _ _ q328 q6 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                    have q442 := Oom.fuse_both _ _ _ _ _ _ q441 q8 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999)
                                                      (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                                    have q443 := Oom.fuse_cancel _ _ _ _ _ _ q442 q10 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q444 := Oom.fuse_both _ _ _ _ _ _ q443 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q445 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                                                    have q446 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999)
                                                    have q447 := Oom.fuse_right _ _ _ _ _ _ q445 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999)
                                                      (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) q446
                                                    have q448 := Oom.fuse_cancel _ _ _ _ _ _ q447 q6 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q449 := Oom.fuse_both _ _ _ _ _ _ q448 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q450 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000)
                                                      (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                    have q451 := Oom.fuse_cancel _ _ _ _ _ _ q450 (Oom.V c.R) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999)
                                                      (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q452 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    have q453 := Oom.fuse_both _ _ _ _ _ _ q451 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q452
                                                    have q454 := Oom.fuse_pos _ _ _ _ _ _ q453 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q87
                                                    have q455 := Oom.fuse_pos _ _ _ _ _ _ q449 rfl rfl rfl true _ q454 q129
                                                    have q456 := Oom.fuse_both _ _ _ _ _ _ q332 q6 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
                                                    have q457 := Oom.fuse_cancel _ _ _ _ _ _ q456 q8 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q458 := Oom.fuse_both _ _ _ _ _ _ q457 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q459 := Oom.fuse_pos _ _ _ _ _ _ q458 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q455 q307
                                                    have q460 := Oom.fuse_pos _ _ _ _ _ _ q444 rfl rfl rfl true _ q459 q385
                                                    have q461 := Oom.fuse_pos _ _ _ _ _ _ q440 rfl rfl rfl true _ q460 q400
                                                    have q462 := Oom.fuse_cancel _ _ _ _ _ _ q211 q210 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q463 := Oom.fuse_both _ _ _ _ _ _ q462 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q464 := Oom.fuse_neg _ _ _ _ _ _ q463 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q461
                                                    have q465 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q221 q435 q464)
                                                    have q466 := Oom.fuse_cancel _ _ _ _ _ _ q163 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q467 := Oom.fuse_cancel _ _ _ _ _ _ q466 q210 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q468 := Oom.fuse_both _ _ _ _ _ _ q467 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q469 := Oom.fuse_pos _ _ _ _ _ _ q468 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q465
                                                    have q470 := Oom.fuse_neg _ _ _ _ _ _ q214 rfl rfl rfl false false q469
                                                    have q471 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q177 (Oom.dot (Int.ofNat 1) q210 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                      (@Oom.eq_le _ _ (@P_eq c))) q470
                                                    have q472 := Oom.fuse_pos _ _ _ _ _ _ q193 rfl rfl rfl true _ q208 (Oom.FM.Forward.toHolds _ _ q471)
                                                    have q473 := Oom.fuse_neg _ _ _ _ _ _ q188 rfl rfl rfl false false q472
                                                    have q474 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
                                                    have q475 := Oom.fuse_left _ _ _ _ _ _ q474 q6 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                    have q476 := Oom.fuse_both _ _ _ _ _ _ q475 q8 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999)
                                                      (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                                                    have q477 := Oom.fuse_cancel _ _ _ _ _ _ q476 q10 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q478 := Oom.fuse_both _ _ _ _ _ _ q477 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                    have q479 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000) (Int.ofNat 1)
                                                    have q480 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995)
                                                    have q481 := Oom.fuse_both _ _ _ _ _ _ q479 q6 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q480
                                                    have q482 := Oom.fuse_cancel _ _ _ _ _ _ q481 q8 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q483 := Oom.fuse_both _ _ _ _ _ _ q482 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q484 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                                                    have q485 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999)
                                                    have q486 := Oom.fuse_right _ _ _ _ _ _ q484 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999)
                                                      (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) q485
                                                    have q487 := Oom.fuse_cancel _ _ _ _ _ _ q486 q6 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q488 := Oom.fuse_both _ _ _ _ _ _ q487 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q489 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000)
                                                      (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                    have q490 := Oom.fuse_cancel _ _ _ _ _ _ q489 (Oom.V c.R) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999)
                                                      (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q491 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    have q492 := Oom.fuse_both _ _ _ _ _ _ q490 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q491
                                                    have q493 := Oom.fuse_pos _ _ _ _ _ _ q492 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q87
                                                    have q494 := Oom.fuse_pos _ _ _ _ _ _ q488 rfl rfl rfl true _ q493 q129
                                                    have q495 := Oom.fuse_pos _ _ _ _ _ _ q483 rfl rfl rfl true _ q494 q307
                                                    have q496 := Oom.fuse_pos _ _ _ _ _ _ q478 rfl rfl rfl true _ q495 q385
                                                    have q497 := Oom.fuse_both _ _ _ _ _ _ q437 q10 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                                                    have q498 := Oom.fuse_cancel _ _ _ _ _ _ q497 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q499 := Oom.fuse_both _ _ _ _ _ _ q498 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q500 := Oom.fuse_pos _ _ _ _ _ _ q499 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q496 q400
                                                    have q501 := Oom.fuse_cancel _ _ _ _ _ _ q171 q172 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q502 := Oom.fuse_both _ _ _ _ _ _ q501 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q503 := Oom.fuse_neg _ _ _ _ _ _ q502 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q500
                                                    have q504 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q183 q473 q503)
                                                    have q505 := Oom.fuse_cancel _ _ _ _ _ _ q165 q172 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q506 := Oom.fuse_both _ _ _ _ _ _ q505 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q507 := Oom.fuse_pos _ _ _ _ _ _ q506 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q504
                                                    have q508 := Oom.fuse_neg _ _ _ _ _ _ q175 rfl rfl rfl false false q507
                                                    have q509 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q150 (Oom.dot (Int.ofNat 1) q172 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                      (Oom.eq_le _ _ (E_eq c))) q508
                                                    have q510 := Oom.fuse_pos _ _ _ _ _ _ q167 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q509)
                                                    have q511 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r ^ 3 :)) _ (@Eq.refl ℕ 3) (@Eq.refl Bool true)
                                                    have q512 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 3)
                                                    have q513 := Oom.fuse_right _ _ _ _ _ _ q512 (Oom.V c.R) (Int.ofNat 3) (Int.negSucc 0) rfl
                                                    have q514 := Oom.fuse_left _ _ _ _ _ _ q513 (Oom.L c.r) (Int.ofNat 3) (Int.ofNat 1) rfl
                                                    have q515 := Oom.fuse_cancel _ _ _ _ _ _ q514 q149 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q516 := Oom.fuse_both _ _ _ _ _ _ q515 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q517 := Oom.fuse_right _ _ _ _ _ _ q5 (Oom.V c.R) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q518 := Oom.fuse_left _ _ _ _ _ _ q517 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q519 := Oom.fuse_cancel _ _ _ _ _ _ q518 (Oom.L c.r) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q520 := Oom.fuse_both _ _ _ _ _ _ q519 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q521 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q522 := Oom.fuse_cancel _ _ _ _ _ _ q521 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q523 := Oom.fuse_both _ _ _ _ _ _ q522 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q524 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R :))
                                                    have q525 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) (Oom.dot (Int.ofNat 1) (Oom.V c.R) Oom.dotZ)) :) q524
                                                    have q526 := Oom.fuse_pos _ _ _ _ _ _ q523 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q525
                                                    have q527 := Oom.fuse_neg _ _ _ _ _ _ q520 rfl rfl rfl false false q526
                                                    have q528 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.r) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) Oom.dotZ))) :) _
                                                      (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (r_eq c))) q527
                                                    have q529 := Oom.fuse_cancel _ _ _ _ _ _ q521 (Oom.L c.r) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q530 := Oom.fuse_both _ _ _ _ _ _ q529 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q531 := Oom.fuse_pos _ _ _ _ _ _ q530 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q528)
                                                    have q532 := Oom.fuse_neg _ _ _ _ _ _ q516 rfl rfl rfl false false q531
                                                    have q533 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 3000000000000000000000000000000000000000000000000000001)
                                                    have q534 := Oom.fuse_cancel _ _ _ _ _ _ q533 (Oom.V c.R) (Int.negSucc 2) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q535 := @Eq.refl ℤ (Int.negSucc 3000000000000000000000000000000000000000000000000000000)
                                                    have q536 := Oom.fuse_both _ _ _ _ _ _ q534 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q535
                                                    have q537 := Oom.fuse_pos _ _ _ _ _ _ q536 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q87
                                                    have q538 := Oom.fuse_cancel _ _ _ _ _ _ q131 q149 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q539 := Oom.fuse_both _ _ _ _ _ _ q538 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                    have q540 := Oom.fuse_neg _ _ _ _ _ _ q539 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q537
                                                    have q541 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q149 (Oom.dot (Int.ofNat 3) (Oom.L c.r) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                      (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q149 Oom.dotZ))) _ q511 q532 q540
                                                    have q542 := Oom.fuse_pos _ _ _ _ _ _ q161 rfl rfl rfl true _ q510 (Oom.FM.Forward.toHolds _ _ q541)
                                                    have q543 := Oom.fuse_neg _ _ _ _ _ _ q154 rfl rfl rfl false false q542
                                                    have q544 := Oom.fuse_left _ _ _ _ _ _ q40 (Oom.V c.R) (Int.negSucc 2) (Int.negSucc 2) rfl
                                                    have q545 := Oom.fuse_left _ _ _ _ _ _ q544 q6 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                    have q546 := Oom.fuse_left _ _ _ _ _ _ q545 q8 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                    have q547 := Oom.fuse_both _ _ _ _ _ _ q546 q10 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                                                    have q548 := Oom.fuse_cancel _ _ _ _ _ _ q547 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q549 := Oom.fuse_both _ _ _ _ _ _ q548 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                    have q550 := Oom.fuse_left _ _ _ _ _ _ q474 (Oom.V c.R) (Int.negSucc 2) (Int.negSucc 2) rfl
                                                    have q551 := Oom.fuse_left _ _ _ _ _ _ q550 q6 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                    have q552 := Oom.fuse_both _ _ _ _ _ _ q551 q8 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999)
                                                      (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                                                    have q553 := Oom.fuse_cancel _ _ _ _ _ _ q552 q10 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q554 := Oom.fuse_both _ _ _ _ _ _ q553 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                    have q555 := Oom.fuse_left _ _ _ _ _ _ q479 (Oom.V c.R) (Int.negSucc 2) (Int.negSucc 2) rfl
                                                    have q556 := Oom.fuse_both _ _ _ _ _ _ q555 q6 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q480
                                                    have q557 := Oom.fuse_cancel _ _ _ _ _ _ q556 q8 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q558 := Oom.fuse_both _ _ _ _ _ _ q557 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q559 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000003)
                                                      (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000003000000000000000000000000000000000000000000000000000001)
                                                    have q560 := Oom.fuse_cancel _ _ _ _ _ _ q559 (Oom.V c.R) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000002)
                                                      (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q561 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000)
                                                    have q562 := Oom.fuse_both _ _ _ _ _ _ q560 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q561
                                                    have q563 := Oom.fuse_pos _ _ _ _ _ _ q562 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q87
                                                    have q564 := Oom.fuse_both _ _ _ _ _ _ q484 (Oom.V c.R) (Int.negSucc 2) (Int.negSucc 999999999999999999999999999999999999)
                                                      (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000002) rfl
                                                    have q565 := Oom.fuse_cancel _ _ _ _ _ _ q564 q6 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q566 := Oom.fuse_both _ _ _ _ _ _ q565 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q567 := Oom.fuse_pos _ _ _ _ _ _ q566 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q563 q129
                                                    have q568 := Oom.fuse_pos _ _ _ _ _ _ q558 rfl rfl rfl true _ q567 q307
                                                    have q569 := Oom.fuse_pos _ _ _ _ _ _ q554 rfl rfl rfl true _ q568 q385
                                                    have q570 := Oom.fuse_pos _ _ _ _ _ _ q549 rfl rfl rfl true _ q569 q400
                                                    have q571 := Oom.fuse_cancel _ _ _ _ _ _ q135 q148 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q572 := Oom.fuse_both _ _ _ _ _ _ q571 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q573 := Oom.fuse_neg _ _ _ _ _ _ q572 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q570
                                                    have q574 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q148 (Oom.dot (Int.ofNat 1) q149 (Oom.dot (Int.ofNat 1) q150 Oom.dotZ)))))
                                                      (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q148 Oom.dotZ))) _ (And.left q147) q543 q573
                                                    have q575 := Oom.fuse_cancel _ _ _ _ _ _ q143 q148 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q576 := Oom.fuse_both _ _ _ _ _ _ q575 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q577 := Oom.fuse_pos _ _ _ _ _ _ q576 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q574)
                                                    have q578 := Oom.fuse_left _ _ _ _ _ _ q135 q148 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q579 := Oom.fuse_cancel _ _ _ _ _ _ q578 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q580 := Oom.fuse_both _ _ _ _ _ _ q579 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q581 := Oom.fuse_neg _ _ _ _ _ _ q580 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q577
                                                    have q582 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) (Oom.dot (Int.ofNat 1) q148 Oom.dotZ)))) _ q146 q581
                                                    have q583 := Oom.fuse_pos _ _ _ _ _ _ q145 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q582)
                                                    have q584 := Oom.fuse_neg _ _ _ _ _ _ q138 rfl rfl rfl false false q583
                                                    have q585 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q14 (Oom.dot (Int.ofNat 1) (Oom.L q2) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                      (@Signed.bound q2 a)) q584
                                                    have q586 := Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl true _ q130 (Oom.FM.Forward.toHolds _ _ q585)
                                                    have q587 := Oom.fuse_neg _ _ _ _ _ _ q18 rfl rfl rfl false false q586
                                                    have q588 := Oom.fuse_cancel _ _ _ _ _ _ q40 q6 (Int.negSucc 295) (Int.ofNat 296) rfl
                                                    have q589 := Oom.fuse_cancel _ _ _ _ _ _ q588 q8 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                    have q590 := Oom.fuse_cancel _ _ _ _ _ _ q589 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q591 := Oom.fuse_cancel _ _ _ _ _ _ q590 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q592 := Oom.fuse_cancel _ _ _ _ _ _ q591 (Oom.L q3) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q593 := Oom.fuse_both _ _ _ _ _ _ q592 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q594 := Oom.Laws.L_leRow _ _ (@Signed.bound (fastExp c) b)
                                                    let q596 := Oom.L (c.E * c.s ^ shield 300)
                                                    let q597 := Oom.L (c.s ^ shield 300)
                                                    have q600 := fun (q595 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q596 (Oom.dot (Int.ofNat 1) q597 (Oom.dot (Int.ofNat 1) q150 Oom.dotZ)))))
                                                      (q598 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q596 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                      (@Oom.Order.ins _ q596 _ _ _ (@Oom.Order.step _ _ q150 q597 _ _ rfl) rfl) q595) q598
                                                    have q601 := Oom.fuse_left _ _ _ _ _ _ q13 q150 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q602 := Oom.fuse_left _ _ _ _ _ _ q601 q597 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                    have q603 := Oom.fuse_cancel _ _ _ _ _ _ q602 q596 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q604 := Oom.fuse_both _ _ _ _ _ _ q603 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q605 := Oom.fuse_both _ _ _ _ _ _ q40 q6 (Int.negSucc 295) (Int.ofNat 300) (Int.ofNat 4) rfl
                                                    have q606 := Oom.fuse_left _ _ _ _ _ _ q605 q8 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                    have q607 := Oom.fuse_left _ _ _ _ _ _ q606 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q608 := Oom.fuse_left _ _ _ _ _ _ q607 q12 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q609 := Oom.fuse_left _ _ _ _ _ _ q608 q150 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q610 := Oom.fuse_cancel _ _ _ _ _ _ q609 q597 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q611 := Oom.fuse_both _ _ _ _ _ _ q610 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q612 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ shield 300 :)) _ (shield_eq 300) (@Eq.refl Bool true)
                                                    have q613 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 300)
                                                    have q614 := Oom.fuse_right _ _ _ _ _ _ q613 q6 (Int.ofNat 300) (Int.negSucc 0) rfl
                                                    have q615 := Oom.fuse_left _ _ _ _ _ _ q614 q410 (Int.ofNat 300) (Int.ofNat 1) rfl
                                                    have q616 := Oom.fuse_cancel _ _ _ _ _ _ q615 q597 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q617 := Oom.fuse_both _ _ _ _ _ _ q616 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q618 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q619 := Oom.fuse_left _ _ _ _ _ _ q618 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q620 := Oom.fuse_cancel _ _ _ _ _ _ q619 q410 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q621 := Oom.fuse_both _ _ _ _ _ _ q620 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q622 := Oom.fuse_cancel _ _ _ _ _ _ q40 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q623 := Oom.fuse_cancel _ _ _ _ _ _ q622 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q624 := Oom.fuse_both _ _ _ _ _ _ q623 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q625 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
                                                    have q626 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) (Oom.dot (Int.ofNat 1) q6 Oom.dotZ)) :) q625
                                                    have q627 := Oom.fuse_pos _ _ _ _ _ _ q624 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q626
                                                    have q628 := Oom.fuse_neg _ _ _ _ _ _ q621 rfl rfl rfl false false q627
                                                    have q629 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q410 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) Oom.dotZ))) :) _
                                                      (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (s_eq c))) q628
                                                    have q630 := Oom.fuse_cancel _ _ _ _ _ _ q622 q410 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q631 := Oom.fuse_both _ _ _ _ _ _ q630 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q632 := Oom.fuse_pos _ _ _ _ _ _ q631 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q629)
                                                    have q633 := Oom.fuse_neg _ _ _ _ _ _ q617 rfl rfl rfl false false q632
                                                    have q634 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 300) (Int.ofNat 1)
                                                    have q635 := Oom.fuse_right _ _ _ _ _ _ q634 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 299999999999999999999999999999999999999) rfl
                                                    have q636 := Oom.fuse_cancel _ _ _ _ _ _ q635 q6 (Int.negSucc 299) (Int.ofNat 1) rfl
                                                    have q637 := Oom.fuse_both _ _ _ _ _ _ q636 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q638 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 300000000000000000000000000000000000000)
                                                      (Int.ofNat 300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                    have q639 := Oom.fuse_cancel _ _ _ _ _ _ q638 (Oom.V c.R) (Int.negSucc 299999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q640 := @Eq.refl ℤ (Int.negSucc 300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    have q641 := Oom.fuse_both _ _ _ _ _ _ q639 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q640
                                                    have q642 := Oom.fuse_pos _ _ _ _ _ _ q641 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q87
                                                    have q643 := Oom.fuse_pos _ _ _ _ _ _ q637 rfl rfl rfl true _ q642 q129
                                                    have q644 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 300) (Int.negSucc 299) rfl
                                                    have q645 := Oom.fuse_cancel _ _ _ _ _ _ q644 q597 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q646 := Oom.fuse_both _ _ _ _ _ _ q645 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                    have q647 := Oom.fuse_neg _ _ _ _ _ _ q646 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q643
                                                    have q648 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q597 (Oom.dot (Int.ofNat 300) q410 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                      (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q597 Oom.dotZ))) _ q612 q633 q647
                                                    have q649 := Oom.fuse_pos _ _ _ _ _ _ q611 rfl rfl rfl true _ q510 (Oom.FM.Forward.toHolds _ _ q648)
                                                    have q650 := Oom.fuse_neg _ _ _ _ _ _ q604 rfl rfl rfl false false q649
                                                    have q651 := Oom.fuse_left _ _ _ _ _ _ q40 q6 (Int.negSucc 295) (Int.negSucc 295) rfl
                                                    have q652 := Oom.fuse_left _ _ _ _ _ _ q651 q8 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                    have q653 := Oom.fuse_both _ _ _ _ _ _ q652 q10 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                                                    have q654 := Oom.fuse_cancel _ _ _ _ _ _ q653 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q655 := Oom.fuse_both _ _ _ _ _ _ q654 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                    have q656 := Oom.fuse_left _ _ _ _ _ _ q474 q6 (Int.negSucc 295) (Int.negSucc 295) rfl
                                                    have q657 := Oom.fuse_both _ _ _ _ _ _ q656 q8 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999)
                                                      (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                                                    have q658 := Oom.fuse_cancel _ _ _ _ _ _ q657 q10 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q659 := Oom.fuse_both _ _ _ _ _ _ q658 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q660 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000000000000000000296) (Int.ofNat 1)
                                                    have q661 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000295999999999999999999999999999999999999)
                                                    have q662 := Oom.fuse_right _ _ _ _ _ _ q660 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999)
                                                      (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000295999999999999999999999999999999999999) q661
                                                    have q663 := Oom.fuse_cancel _ _ _ _ _ _ q662 q6 (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000295) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q664 := Oom.fuse_both _ _ _ _ _ _ q663 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q665 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000000000000000000296000000000000000000000000000000000000)
                                                      (Int.ofNat 1000000000000000001000000000000000000000000000000010000000000000000000296000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                    have q666 := Oom.fuse_cancel _ _ _ _ _ _ q665 (Oom.V c.R) (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000295999999999999999999999999999999999999)
                                                      (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q667 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000296000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    have q668 := Oom.fuse_both _ _ _ _ _ _ q666 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q667
                                                    have q669 := Oom.fuse_pos _ _ _ _ _ _ q668 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q87
                                                    have q670 := Oom.fuse_pos _ _ _ _ _ _ q664 rfl rfl rfl true _ q669 q129
                                                    have q671 := Oom.fuse_both _ _ _ _ _ _ q479 q6 (Int.negSucc 295) (Int.negSucc 999999999999999999)
                                                      (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000295) rfl
                                                    have q672 := Oom.fuse_cancel _ _ _ _ _ _ q671 q8 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q673 := Oom.fuse_both _ _ _ _ _ _ q672 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q674 := Oom.fuse_pos _ _ _ _ _ _ q673 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q670 q307
                                                    have q675 := Oom.fuse_pos _ _ _ _ _ _ q659 rfl rfl rfl true _ q674 q385
                                                    have q676 := Oom.fuse_pos _ _ _ _ _ _ q655 rfl rfl rfl true _ q675 q400
                                                    have q677 := Oom.fuse_cancel _ _ _ _ _ _ q13 q596 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q678 := Oom.fuse_both _ _ _ _ _ _ q677 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q679 := Oom.fuse_neg _ _ _ _ _ _ q678 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q676
                                                    have q680 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q600 q650 q679)
                                                    have q681 := Oom.fuse_cancel _ _ _ _ _ _ q591 q596 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q682 := Oom.fuse_both _ _ _ _ _ _ q681 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q683 := Oom.fuse_pos _ _ _ _ _ _ q682 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q680
                                                    have q684 := Oom.fuse_left _ _ _ _ _ _ q13 q596 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q685 := Oom.fuse_cancel _ _ _ _ _ _ q684 (Oom.L (fastExp c)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q686 := Oom.fuse_both _ _ _ _ _ _ q685 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q687 := Oom.fuse_neg _ _ _ _ _ _ q686 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q683
                                                    have q688 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (fastExp c)) (Oom.dot (Int.ofNat 1) q596 Oom.dotZ)))) _
                                                      (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q687
                                                    have q689 := Oom.fuse_cancel _ _ _ _ _ _ q591 (Oom.L (fastExp c)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q690 := Oom.fuse_both _ _ _ _ _ _ q689 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q691 := Oom.fuse_pos _ _ _ _ _ _ q690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q688)
                                                    have q692 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L (fastExp c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q693 := Oom.fuse_cancel _ _ _ _ _ _ q692 (Oom.L q3) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q694 := Oom.fuse_both _ _ _ _ _ _ q693 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q695 := Oom.fuse_neg _ _ _ _ _ _ q694 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q691
                                                    have q696 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) (Oom.dot (Int.ofNat 1) (Oom.L (fastExp c)) Oom.dotZ)))) _ q594 q695
                                                    have q697 := Oom.fuse_pos _ _ _ _ _ _ q593 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q696)
                                                    have q698 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L q3) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q699 := Oom.fuse_cancel _ _ _ _ _ _ q698 q16 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q700 := Oom.fuse_both _ _ _ _ _ _ q699 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q701 := Oom.fuse_neg _ _ _ _ _ _ q700 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q697
                                                    have q702 := Oom.fuse_both _ _ _ _ _ _ q40 q6 (Int.ofNat 296) (Int.negSucc 395) (Int.negSucc 99) rfl
                                                    have q703 := Oom.fuse_cancel _ _ _ _ _ _ q702 q8 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                    have q704 := Oom.fuse_cancel _ _ _ _ _ _ q703 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q705 := Oom.fuse_cancel _ _ _ _ _ _ q704 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q706 := Oom.fuse_cancel _ _ _ _ _ _ q705 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q707 := Oom.fuse_both _ _ _ _ _ _ q706 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                    have q708 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100) (Int.ofNat 1)
                                                    have q709 := Oom.fuse_right _ _ _ _ _ _ q708 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 99999999999999999999999999999999999999) rfl
                                                    have q710 := Oom.fuse_cancel _ _ _ _ _ _ q709 q6 (Int.negSucc 99) (Int.ofNat 1) rfl
                                                    have q711 := Oom.fuse_both _ _ _ _ _ _ q710 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                    have q712 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000000000000000000000000000000000000)
                                                      (Int.ofNat 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    have q713 := Oom.fuse_cancel _ _ _ _ _ _ q712 (Oom.V c.R) (Int.negSucc 99999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q714 := @Eq.refl ℤ (Int.negSucc 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998)
                                                    have q715 := Oom.fuse_both _ _ _ _ _ _ q713 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q714
                                                    have q716 := Oom.fuse_pos _ _ _ _ _ _ q715 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q87
                                                    have q717 := Oom.fuse_pos _ _ _ _ _ _ q711 rfl rfl rfl true _ q716 q129
                                                    have q721 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 395) (Int.ofNat 396) rfl
                                                    have q722 := Oom.fuse_right _ _ _ _ _ _ q721 q8 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                    have q723 := Oom.fuse_right _ _ _ _ _ _ q722 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q724 := Oom.fuse_right _ _ _ _ _ _ q723 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                    have q725 := Oom.fuse_left _ _ _ _ _ _ q724 (Oom.L (graphExp c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q726 := Oom.fuse_cancel _ _ _ _ _ _ q725 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q727 := Oom.fuse_both _ _ _ _ _ _ q726 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q728 := Oom.fuse_cancel _ _ _ _ _ _ q40 q6 (Int.ofNat 396) (Int.negSucc 395) rfl
                                                    have q729 := Oom.fuse_cancel _ _ _ _ _ _ q728 q8 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                    have q730 := Oom.fuse_cancel _ _ _ _ _ _ q729 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q731 := Oom.fuse_cancel _ _ _ _ _ _ q730 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q732 := Oom.fuse_cancel _ _ _ _ _ _ q731 (Oom.L (graphExp c)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q733 := Oom.fuse_both _ _ _ _ _ _ q732 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    let q735 := Oom.L (c.E * c.s ^ shield 400)
                                                    have q737 := fun (q734 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (graphExp c)) (Oom.dot (Int.negSucc 0) q735 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                      (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q735 _ _ _ rfl) q734)
                                                    let q739 := Oom.L (c.s ^ shield 400)
                                                    have q743 := fun (q738 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q735 (Oom.dot (Int.negSucc 0) q739 (Oom.dot (Int.negSucc 0) q150 Oom.dotZ)))))
                                                      (q740 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q150 Oom.dotZ))) (q741 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                      (Int.negSucc 0) q739 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q735 _ _ _ (@Oom.Order.step _ _ q150 q739 _ _ rfl) rfl) q738) q740 q741
                                                    have q744 := Oom.fuse_left _ _ _ _ _ _ q724 q150 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q745 := Oom.fuse_left _ _ _ _ _ _ q744 q739 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q746 := Oom.fuse_cancel _ _ _ _ _ _ q745 q735 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q747 := Oom.fuse_both _ _ _ _ _ _ q746 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q748 := Oom.fuse_both _ _ _ _ _ _ q40 q6 (Int.ofNat 396) (Int.negSucc 399) (Int.negSucc 3) rfl
                                                    have q749 := Oom.fuse_left _ _ _ _ _ _ q748 q8 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                                                    have q750 := Oom.fuse_left _ _ _ _ _ _ q749 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q751 := Oom.fuse_left _ _ _ _ _ _ q750 q12 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                    have q752 := Oom.fuse_left _ _ _ _ _ _ q751 q150 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q753 := Oom.fuse_cancel _ _ _ _ _ _ q752 q739 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q754 := Oom.fuse_both _ _ _ _ _ _ q753 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q755 := Oom.fuse_cancel _ _ _ _ _ _ q40 q6 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                    have q756 := Oom.fuse_cancel _ _ _ _ _ _ q755 q8 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                    have q757 := Oom.fuse_cancel _ _ _ _ _ _ q756 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q758 := Oom.fuse_cancel _ _ _ _ _ _ q757 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q759 := Oom.fuse_cancel _ _ _ _ _ _ q758 q150 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q760 := Oom.fuse_both _ _ _ _ _ _ q759 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q763 := fun (q761 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q150 q180))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (E_eq c)))
                                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q172 q150 _ q180 rfl) q761)
                                                    have q764 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                    have q765 := Oom.fuse_right _ _ _ _ _ _ q764 q8 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                    have q766 := Oom.fuse_right _ _ _ _ _ _ q765 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q767 := Oom.fuse_right _ _ _ _ _ _ q766 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                    have q768 := Oom.fuse_left _ _ _ _ _ _ q767 q172 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q769 := Oom.fuse_cancel _ _ _ _ _ _ q768 q150 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q770 := Oom.fuse_both _ _ _ _ _ _ q769 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q775 := fun (q771 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q172 (Oom.dot (Int.negSucc 0) q177 (Oom.dot (Int.negSucc 0) q178 Oom.dotZ)))))
                                                      (q772 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q178 Oom.dotZ))) (q773 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                      (Int.negSucc 0) q177 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q172 _ _ _ (@Oom.Order.step _ _ q178 q177 _ _ rfl) rfl) q771) q772 q773
                                                    have q776 := Oom.fuse_left _ _ _ _ _ _ q766 q178 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q777 := Oom.fuse_right _ _ _ _ _ _ q776 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                    have q778 := Oom.fuse_left _ _ _ _ _ _ q777 q177 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q779 := Oom.fuse_cancel _ _ _ _ _ _ q778 q172 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q780 := Oom.fuse_both _ _ _ _ _ _ q779 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q781 := Oom.fuse_left _ _ _ _ _ _ q756 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q782 := Oom.fuse_left _ _ _ _ _ _ q781 q178 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q783 := Oom.fuse_cancel _ _ _ _ _ _ q782 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q784 := Oom.fuse_cancel _ _ _ _ _ _ q783 q177 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q785 := Oom.fuse_both _ _ _ _ _ _ q784 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q788 := fun (q786 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q178 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                                      (Oom.eq_le _ _ (Oom.eq_bwd _ _ (T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q178 _ _ rfl) q786)
                                                    have q789 := Oom.fuse_right _ _ _ _ _ _ q5 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q790 := Oom.fuse_left _ _ _ _ _ _ q789 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q791 := Oom.fuse_cancel _ _ _ _ _ _ q790 q178 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q792 := Oom.fuse_both _ _ _ _ _ _ q791 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q793 := Oom.fuse_cancel _ _ _ _ _ _ q40 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q794 := Oom.fuse_cancel _ _ _ _ _ _ q793 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q795 := Oom.fuse_both _ _ _ _ _ _ q794 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q796 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                                                    have q797 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.negSucc 0) q10 Oom.dotZ)) :) q796
                                                    have q798 := Oom.fuse_pos _ _ _ _ _ _ q795 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q797
                                                    have q799 := Oom.fuse_neg _ _ _ _ _ _ q792 rfl rfl rfl false false q798
                                                    have q800 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q788 q799)
                                                    have q801 := Oom.fuse_cancel _ _ _ _ _ _ q793 q178 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q802 := Oom.fuse_both _ _ _ _ _ _ q801 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q803 := Oom.fuse_pos _ _ _ _ _ _ q802 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q800
                                                    have q806 := fun (q804 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q177 q219))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@P_eq c)))
                                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q210 q177 _ q219 rfl) q804)
                                                    have q807 := Oom.fuse_right _ _ _ _ _ _ q765 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q808 := Oom.fuse_left _ _ _ _ _ _ q807 q210 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q809 := Oom.fuse_cancel _ _ _ _ _ _ q808 q177 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q810 := Oom.fuse_both _ _ _ _ _ _ q809 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    let q813 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q216 Oom.dotZ)
                                                    have q814 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                                    have q815 := Oom.binary_eq _ _ (p_eq c) (Binary.pow c.dp q814)
                                                    have q816 := Oom.binary_eq _ _ (h_eq c) (Binary.pow (shield 10000) q815)
                                                    have q817 := Binary.pow 4 (Oom.binary_eq _ _ (s_eq c) (Binary.pow c.S q814))
                                                    have q819 := fun (q811 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q210 (Oom.dot (Int.ofNat 1) q216 q238)))) (q812 : Oom.Miss false q813) =>
                                                      Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul (Binary.pow c.h q814) q816) q817 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q210 _ _ _
                                                      (@Oom.Order.step _ _ q217 q216 _ q238 rfl) rfl) q811) q812
                                                    have q820 := Oom.fuse_left _ _ _ _ _ _ q807 q217 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q821 := Oom.fuse_left _ _ _ _ _ _ q820 q216 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                    have q822 := Oom.fuse_cancel _ _ _ _ _ _ q821 q210 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q823 := Oom.fuse_both _ _ _ _ _ _ q822 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q824 := Oom.fuse_left _ _ _ _ _ _ q755 q8 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                                                    have q825 := Oom.fuse_left _ _ _ _ _ _ q824 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q826 := Oom.fuse_left _ _ _ _ _ _ q825 q217 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q827 := Oom.fuse_cancel _ _ _ _ _ _ q826 q216 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q828 := Oom.fuse_both _ _ _ _ _ _ q827 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q829 := Oom.fuse_cancel _ _ _ _ _ _ q40 q8 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                    have q830 := Oom.fuse_cancel _ _ _ _ _ _ q829 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q831 := Oom.fuse_cancel _ _ _ _ _ _ q830 q217 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q832 := Oom.fuse_both _ _ _ _ _ _ q831 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    let q834 := Oom.dot (Int.negSucc 0) (Oom.L q209) Oom.dotZ
                                                    have q838 := fun (q833 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q217 (Oom.dot (Int.negSucc 0) q236 q834)))) (q835 : Oom.Miss false (Oom.dot
                                                      (Int.negSucc 0) Oom.dotU q834)) (q836 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q236 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q217 _ _ _ (@Oom.Order.step _ _ _ q236 _ q834 rfl) rfl) q833) q835 q836
                                                    have q839 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                    have q840 := Oom.fuse_right _ _ _ _ _ _ q839 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q841 := Oom.fuse_left _ _ _ _ _ _ q840 (Oom.L q209) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q842 := Oom.fuse_left _ _ _ _ _ _ q841 q236 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q843 := Oom.fuse_cancel _ _ _ _ _ _ q842 q217 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q844 := Oom.fuse_both _ _ _ _ _ _ q843 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q845 := Oom.fuse_left _ _ _ _ _ _ q829 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q846 := Oom.fuse_left _ _ _ _ _ _ q845 (Oom.L q209) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q847 := Oom.fuse_cancel _ _ _ _ _ _ q846 q236 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q848 := Oom.fuse_both _ _ _ _ _ _ q847 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q849 := Oom.fuse_cancel _ _ _ _ _ _ q40 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q850 := Oom.fuse_cancel _ _ _ _ _ _ q849 (Oom.L q209) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q851 := Oom.fuse_both _ _ _ _ _ _ q850 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q852 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q209) (Oom.dot (Int.negSucc 0) q12 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _
                                                      (@Eq.refl ℕ q209))
                                                    have q853 := Oom.fuse_pos _ _ _ _ _ _ q851 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q852
                                                    have q856 := fun (q854 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q236 q312))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (h_eq c)))
                                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q261 q236 _ q312 rfl) q854)
                                                    have q857 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                                    have q858 := Oom.fuse_right _ _ _ _ _ _ q258 q8 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                                    have q859 := Oom.fuse_left _ _ _ _ _ _ q858 (Oom.L c.p) (Int.negSucc 9999) (Int.negSucc 0) rfl
                                                    have q860 := Oom.fuse_cancel _ _ _ _ _ _ q859 q261 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q861 := Oom.fuse_both _ _ _ _ _ _ q860 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q864 := fun (q862 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) =>
                                                      Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q862)
                                                    have q865 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q866 := Oom.fuse_left _ _ _ _ _ _ q865 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q867 := Oom.fuse_cancel _ _ _ _ _ _ q866 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q868 := Oom.fuse_both _ _ _ _ _ _ q867 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q869 := Oom.fuse_cancel _ _ _ _ _ _ q40 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q870 := Oom.fuse_cancel _ _ _ _ _ _ q869 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q871 := Oom.fuse_both _ _ _ _ _ _ q870 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q872 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                                    have q873 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q8 Oom.dotZ)) :) q872
                                                    have q874 := Oom.fuse_pos _ _ _ _ _ _ q871 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q873
                                                    have q875 := Oom.fuse_neg _ _ _ _ _ _ q868 rfl rfl rfl false false q874
                                                    have q876 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q864 q875)
                                                    have q877 := Oom.fuse_cancel _ _ _ _ _ _ q869 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q878 := Oom.fuse_both _ _ _ _ _ _ q877 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q879 := Oom.fuse_pos _ _ _ _ _ _ q878 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q876
                                                    have q880 := Oom.fuse_neg _ _ _ _ _ _ q861 rfl rfl rfl false false q879
                                                    have q881 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q261 (Oom.dot (Int.negSucc 9999) (Oom.L c.p) Oom.dotZ)))) _ q857 q880
                                                    have q882 := Oom.fuse_cancel _ _ _ _ _ _ q829 q261 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q883 := Oom.fuse_both _ _ _ _ _ _ q882 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q884 := Oom.fuse_pos _ _ _ _ _ _ q883 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q881)
                                                    have q885 := Oom.fuse_left _ _ _ _ _ _ q839 q261 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q886 := Oom.fuse_cancel _ _ _ _ _ _ q885 q236 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q887 := Oom.fuse_both _ _ _ _ _ _ q886 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q888 := Oom.fuse_neg _ _ _ _ _ _ q887 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q884
                                                    have q889 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q856 q888)
                                                    have q890 := Oom.fuse_pos _ _ _ _ _ _ q848 rfl rfl rfl true _ q853 q889
                                                    have q891 := Oom.fuse_neg _ _ _ _ _ _ q844 rfl rfl rfl false false q890
                                                    have q892 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                    have q893 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    have q894 := Oom.fuse_right _ _ _ _ _ _ q892 q6 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q893
                                                    have q895 := Oom.fuse_cancel _ _ _ _ _ _ q894 q8 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q896 := Oom.fuse_both _ _ _ _ _ _ q895 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q897 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                    have q898 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                    have q899 := Oom.fuse_right _ _ _ _ _ _ q897 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999)
                                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q898
                                                    have q900 := Oom.fuse_cancel _ _ _ _ _ _ q899 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q901 := Oom.fuse_both _ _ _ _ _ _ q900 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q902 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                    have q903 := Oom.fuse_cancel _ _ _ _ _ _ q902 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                      (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q904 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    have q905 := Oom.fuse_both _ _ _ _ _ _ q903 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q904
                                                    have q906 := Oom.fuse_pos _ _ _ _ _ _ q905 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q87
                                                    have q907 := Oom.fuse_pos _ _ _ _ _ _ q901 rfl rfl rfl false _ q906 q129
                                                    have q908 := Oom.fuse_pos _ _ _ _ _ _ q896 rfl rfl rfl false _ q907 q307
                                                    have q909 := Oom.fuse_right _ _ _ _ _ _ q328 q8 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                    have q910 := Oom.fuse_cancel _ _ _ _ _ _ q909 q10 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q911 := Oom.fuse_both _ _ _ _ _ _ q910 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q912 := Oom.fuse_pos _ _ _ _ _ _ q911 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q908 q385
                                                    have q913 := Oom.fuse_right _ _ _ _ _ _ q40 q10 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                    have q914 := Oom.fuse_cancel _ _ _ _ _ _ q913 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q915 := Oom.fuse_both _ _ _ _ _ _ q914 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q916 := Oom.fuse_pos _ _ _ _ _ _ q915 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q912 q400
                                                    have q917 := Oom.fuse_right _ _ _ _ _ _ q40 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q918 := Oom.fuse_cancel _ _ _ _ _ _ q917 (Oom.L q209) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q919 := Oom.fuse_both _ _ _ _ _ _ q918 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                    have q920 := Oom.fuse_pos _ _ _ _ _ _ q919 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q916 q852
                                                    let q921 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q217 (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.negSucc 9999) q8 Oom.dotZ)))
                                                    have q922 := Oom.FM.Forward.constImp (Oom.Miss false q921) _ q920
                                                    have q923 := Oom.fuse_right _ _ _ _ _ _ q40 q8 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                    have q924 := Oom.fuse_cancel _ _ _ _ _ _ q923 q236 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q925 := Oom.fuse_both _ _ _ _ _ _ q924 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                    have q926 := Oom.fuse_pos _ _ _ _ _ _ q291 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q87
                                                    have q927 := Oom.fuse_pos _ _ _ _ _ _ q287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q926 q129
                                                    have q928 := Oom.fuse_pos _ _ _ _ _ _ q283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q927 q307
                                                    have q929 := Oom.fuse_pos _ _ _ _ _ _ q925 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q928 q889
                                                    have q930 := Oom.FM.Forward.constImp (Oom.Miss false q921) _ q929
                                                    have q931 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q838 q891 q922 q930)
                                                    have q932 := Oom.fuse_pos _ _ _ _ _ _ q832 rfl rfl rfl true _ Oom.miss_zero q931
                                                    have q933 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                    have q934 := Oom.fuse_right _ _ _ _ _ _ q408 q6 (Int.ofNat 4) (Int.negSucc 0) rfl
                                                    have q935 := Oom.fuse_left _ _ _ _ _ _ q934 q410 (Int.ofNat 4) (Int.ofNat 1) rfl
                                                    have q936 := Oom.fuse_cancel _ _ _ _ _ _ q935 q216 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q937 := Oom.fuse_both _ _ _ _ _ _ q936 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q938 := Oom.fuse_neg _ _ _ _ _ _ q937 rfl rfl rfl false false q632
                                                    have q939 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
                                                    have q940 := Oom.fuse_right _ _ _ _ _ _ q939 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999) rfl
                                                    have q941 := Oom.fuse_cancel _ _ _ _ _ _ q940 q6 (Int.negSucc 3) (Int.ofNat 1) rfl
                                                    have q942 := Oom.fuse_both _ _ _ _ _ _ q941 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q943 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000)
                                                      (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                    have q944 := Oom.fuse_cancel _ _ _ _ _ _ q943 (Oom.V c.R) (Int.negSucc 3999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q945 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    have q946 := Oom.fuse_both _ _ _ _ _ _ q944 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q945
                                                    have q947 := Oom.fuse_pos _ _ _ _ _ _ q946 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q87
                                                    have q948 := Oom.fuse_pos _ _ _ _ _ _ q942 rfl rfl rfl true _ q947 q129
                                                    have q949 := Oom.fuse_cancel _ _ _ _ _ _ q764 q216 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q950 := Oom.fuse_both _ _ _ _ _ _ q949 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                    have q951 := Oom.fuse_neg _ _ _ _ _ _ q950 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q948
                                                    have q952 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q216 (Oom.dot (Int.ofNat 4) q410 Oom.dotZ))))
                                                      (Oom.Miss false q813) _ q933 q938 q951
                                                    have q953 := Oom.fuse_pos _ _ _ _ _ _ q828 rfl rfl rfl true _ q932 (Oom.FM.Forward.toHolds _ _ q952)
                                                    have q954 := Oom.fuse_neg _ _ _ _ _ _ q823 rfl rfl rfl false false q953
                                                    have q955 := Oom.fuse_right _ _ _ _ _ _ q40 q6 (Int.negSucc 3) (Int.negSucc 3) rfl
                                                    have q956 := Oom.fuse_cancel _ _ _ _ _ _ q955 q216 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q957 := Oom.fuse_both _ _ _ _ _ _ q956 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                    have q958 := Oom.fuse_pos _ _ _ _ _ _ q946 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q87
                                                    have q959 := Oom.fuse_pos _ _ _ _ _ _ q942 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q958 q129
                                                    have q960 := Oom.fuse_pos _ _ _ _ _ _ q957 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q959 (Oom.FM.Forward.toHolds _ _ q433)
                                                    let q961 := Oom.dot (Int.negSucc 9999) q8 (Oom.dot (Int.ofNat 4) q6 Oom.dotZ)
                                                    have q962 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q210 (Oom.dot (Int.negSucc 0) q12 q961)))) _ q960
                                                    have q963 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q819 q954 q962)
                                                    have q964 := Oom.fuse_cancel _ _ _ _ _ _ q756 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                    have q965 := Oom.fuse_cancel _ _ _ _ _ _ q964 q210 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q966 := Oom.fuse_both _ _ _ _ _ _ q965 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q967 := Oom.fuse_pos _ _ _ _ _ _ q966 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q963
                                                    have q968 := Oom.fuse_neg _ _ _ _ _ _ q810 rfl rfl rfl false false q967
                                                    have q969 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q806 q968)
                                                    have q970 := Oom.fuse_pos _ _ _ _ _ _ q785 rfl rfl rfl true _ q803 q969
                                                    have q971 := Oom.fuse_neg _ _ _ _ _ _ q780 rfl rfl rfl false false q970
                                                    have q972 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                                                    have q973 := Oom.fuse_right _ _ _ _ _ _ q972 q6 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                    have q974 := Oom.fuse_cancel _ _ _ _ _ _ q973 q8 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q975 := Oom.fuse_both _ _ _ _ _ _ q974 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q976 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                    have q977 := Oom.fuse_cancel _ _ _ _ _ _ q976 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                      (Int.ofNat 0))
                                                    have q978 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    have q979 := Oom.fuse_both _ _ _ _ _ _ q977 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q978
                                                    have q980 := Oom.fuse_pos _ _ _ _ _ _ q979 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q87
                                                    have q981 := Oom.fuse_right _ _ _ _ _ _ q892 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999)
                                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                    have q982 := Oom.fuse_cancel _ _ _ _ _ _ q981 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q983 := Oom.fuse_both _ _ _ _ _ _ q982 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q984 := Oom.fuse_pos _ _ _ _ _ _ q983 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q980 q129
                                                    have q985 := Oom.fuse_pos _ _ _ _ _ _ q975 rfl rfl rfl false _ q984 q307
                                                    have q986 := Oom.fuse_right _ _ _ _ _ _ q40 q8 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                    have q987 := Oom.fuse_cancel _ _ _ _ _ _ q986 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q988 := Oom.fuse_both _ _ _ _ _ _ q987 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q989 := Oom.fuse_pos _ _ _ _ _ _ q988 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q985 q385
                                                    have q990 := Oom.fuse_right _ _ _ _ _ _ q40 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q991 := Oom.fuse_cancel _ _ _ _ _ _ q990 q178 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q992 := Oom.fuse_both _ _ _ _ _ _ q991 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                    have q993 := Oom.fuse_pos _ _ _ _ _ _ q992 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q989 q800
                                                    let q994 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q172 (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.negSucc 0) q10 q961)))
                                                    have q995 := Oom.FM.Forward.constImp (Oom.Miss false q994) _ q993
                                                    have q996 := Oom.fuse_right _ _ _ _ _ _ q40 q6 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                    have q997 := Oom.fuse_right _ _ _ _ _ _ q996 q8 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                    have q998 := Oom.fuse_right _ _ _ _ _ _ q997 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q999 := Oom.fuse_cancel _ _ _ _ _ _ q998 q177 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q1000 := Oom.fuse_both _ _ _ _ _ _ q999 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                    have q1001 := Oom.fuse_pos _ _ _ _ _ _ q453 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q87
                                                    have q1002 := Oom.fuse_pos _ _ _ _ _ _ q449 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1001 q129
                                                    have q1003 := Oom.fuse_pos _ _ _ _ _ _ q458 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1002 q307
                                                    have q1004 := Oom.fuse_pos _ _ _ _ _ _ q444 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1003 q385
                                                    have q1005 := Oom.fuse_pos _ _ _ _ _ _ q440 rfl rfl rfl false _ q1004 q400
                                                    have q1006 := Oom.fuse_pos _ _ _ _ _ _ q1000 rfl rfl rfl false _ q1005 q969
                                                    have q1007 := Oom.FM.Forward.constImp (Oom.Miss false q994) _ q1006
                                                    have q1008 := Oom.FM.Forward.lift3 _ _ _ _ q775 q971 q995 q1007
                                                    have q1009 := Oom.fuse_cancel _ _ _ _ _ _ q758 q172 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q1010 := Oom.fuse_both _ _ _ _ _ _ q1009 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q1011 := Oom.fuse_pos _ _ _ _ _ _ q1010 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1008)
                                                    have q1012 := Oom.fuse_neg _ _ _ _ _ _ q770 rfl rfl rfl false false q1011
                                                    have q1013 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q763 q1012)
                                                    have q1014 := Oom.fuse_pos _ _ _ _ _ _ q760 rfl rfl rfl true _ Oom.miss_zero q1013
                                                    have q1015 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ shield 400 :)) _ (shield_eq 400) (@Eq.refl Bool true)
                                                    have q1016 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 400)
                                                    have q1017 := Oom.fuse_right _ _ _ _ _ _ q1016 q6 (Int.negSucc 399) (Int.ofNat 1) rfl
                                                    have q1018 := Oom.fuse_left _ _ _ _ _ _ q1017 q410 (Int.negSucc 399) (Int.negSucc 0) rfl
                                                    have q1019 := Oom.fuse_cancel _ _ _ _ _ _ q1018 q739 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                    have q1020 := Oom.fuse_both _ _ _ _ _ _ q1019 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                    have q1021 := Oom.fuse_neg _ _ _ _ _ _ q1020 rfl rfl rfl false false q431
                                                    have q1022 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q739 (Oom.dot (Int.negSucc 399) q410 Oom.dotZ)))) _ q1015 q1021
                                                    have q1023 := Oom.fuse_pos _ _ _ _ _ _ q754 rfl rfl rfl true _ q1014 (Oom.FM.Forward.toHolds _ _ q1022)
                                                    have q1024 := Oom.fuse_neg _ _ _ _ _ _ q747 rfl rfl rfl false false q1023
                                                    have q1025 := Oom.fuse_right _ _ _ _ _ _ q997 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q1026 := Oom.fuse_right _ _ _ _ _ _ q1025 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q1027 := Oom.fuse_cancel _ _ _ _ _ _ q1026 q150 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q1028 := Oom.fuse_both _ _ _ _ _ _ q1027 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q1029 := Oom.fuse_pos _ _ _ _ _ _ q492 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q87
                                                    have q1030 := Oom.fuse_pos _ _ _ _ _ _ q488 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1029 q129
                                                    have q1031 := Oom.fuse_pos _ _ _ _ _ _ q483 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1030 q307
                                                    have q1032 := Oom.fuse_pos _ _ _ _ _ _ q478 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1031 q385
                                                    have q1033 := Oom.fuse_pos _ _ _ _ _ _ q499 rfl rfl rfl false _ q1032 q400
                                                    have q1034 := Oom.fuse_pos _ _ _ _ _ _ q1028 rfl rfl rfl false _ q1033 q1013
                                                    let q1035 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q735 (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.negSucc 9999) q8 (Oom.dot
                                                      (Int.negSucc 395) q6 Oom.dotZ)))))
                                                    have q1036 := Oom.FM.Forward.constImp (Oom.Miss false q1035) _ q1034
                                                    have q1037 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 400) (Int.ofNat 1)
                                                    have q1038 := Oom.fuse_right _ _ _ _ _ _ q1037 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 399999999999999999999999999999999999999) rfl
                                                    have q1039 := Oom.fuse_cancel _ _ _ _ _ _ q1038 q6 (Int.negSucc 399) (Int.ofNat 1) rfl
                                                    have q1040 := Oom.fuse_both _ _ _ _ _ _ q1039 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                    have q1041 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 400000000000000000000000000000000000000)
                                                      (Int.ofNat 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                    have q1042 := Oom.fuse_cancel _ _ _ _ _ _ q1041 (Oom.V c.R) (Int.negSucc 399999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q1043 := @Eq.refl ℤ (Int.negSucc 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                    have q1044 := Oom.fuse_both _ _ _ _ _ _ q1042 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q1043
                                                    have q1045 := Oom.fuse_pos _ _ _ _ _ _ q1044 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q87
                                                    have q1046 := Oom.fuse_pos _ _ _ _ _ _ q1040 rfl rfl rfl false _ q1045 q129
                                                    have q1047 := Oom.fuse_right _ _ _ _ _ _ q40 q6 (Int.negSucc 399) (Int.negSucc 399) rfl
                                                    have q1048 := Oom.fuse_cancel _ _ _ _ _ _ q1047 q739 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q1049 := Oom.fuse_both _ _ _ _ _ _ q1048 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                    have q1050 := Oom.fuse_pos _ _ _ _ _ _ q1049 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1046 (Oom.FM.Forward.toHolds _ _ q1022)
                                                    have q1051 := Oom.FM.Forward.constImp (Oom.Miss false q1035) _ q1050
                                                    have q1052 := Oom.FM.Forward.lift3 _ _ _ _ q743 q1024 q1036 q1051
                                                    have q1053 := Oom.fuse_cancel _ _ _ _ _ _ q731 q735 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                    have q1054 := Oom.fuse_both _ _ _ _ _ _ q1053 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q1055 := Oom.fuse_pos _ _ _ _ _ _ q1054 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1052)
                                                    have q1056 := Oom.fuse_left _ _ _ _ _ _ q724 q735 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                    have q1057 := Oom.fuse_cancel _ _ _ _ _ _ q1056 (Oom.L (graphExp c)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q1058 := Oom.fuse_both _ _ _ _ _ _ q1057 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                    have q1059 := Oom.fuse_neg _ _ _ _ _ _ q1058 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1055
                                                    have q1060 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q737 q1059)
                                                    have q1061 := Oom.fuse_pos _ _ _ _ _ _ q733 rfl rfl rfl true _ Oom.miss_zero q1060
                                                    have q1062 := Oom.fuse_neg _ _ _ _ _ _ q727 rfl rfl rfl true true q1061
                                                    have q1066 := fun (q1 : Nat.lt (graphExp c) (Int.natAbs a.val + q3)) => have q720 := (fun (q718 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot
                                                      (Int.negSucc 0) (Oom.L (graphExp c)) Oom.dotZ)))) => And.left (@Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q16 _ _ rfl) q718) :);
                                                      have q1063 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q720 q1062) :); have q1064 := (Oom.fuse_pos _ _ _ _ _ _ q707 rfl rfl rfl false _ q717 q1063 :);
                                                      (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q16 (Oom.dot (Int.ofNat 1) q14 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                                         (Oom.dot (Int.negSucc 0) q16 (Oom.dot (Int.ofNat 1) (Oom.L q3) Oom.dotZ)))) _ (And.left q4) q587 q701 q1064 :)
                                                    exact Nat.le_of_not_gt q1066))⟩

set_option maxHeartbeats 4000000 in
lemma addIndex_cost :
    Gates (fun p : _ × _ => addIndex c p.1 p.2) (c.E / c.H) := by
  (suffices q0 : OfNat.ofNat (nat_lit 0) + shield (OfNat.ofNat (nat_lit 65536)) * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) (shellExp c)) + (OfNat.ofNat (nat_lit 0) + shield (OfNat.ofNat (nat_lit 65536)) * (OfNat.ofNat
     (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) (fastExp c))) + OfNat.ofNat (nat_lit 1024) * ((OfNat.ofNat (nat_lit 1) + zspan fun (s : Signed (shellExp c) × Signed (fastExp c)) => s.1.val) + zspan fun (s : Signed
     (shellExp c) × Signed (fastExp c)) => s.2.val) + shield (OfNat.ofNat (nat_lit 65536)) * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) (graphExp c)) ≤ c.E / c.H from (by
      set_option backward.isDefEq.respectTransparency false in
      let q1 := shellExp c
      have q2 := @Finite.instProd _ _ (@Signed.instFinite q1) (@Signed.instFinite (fastExp c))
      have q3 := @Cost.own (Signed q1 × Signed (fastExp c)) instBusProd
      have q4 := Cost.map (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q3) (@Signed.svalue q1)
      have q5 := Cost.map (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q3) (@Signed.svalue (fastExp c))
      have q10 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
      let q11 := Oom.V c.S
      have q12 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.ofNat 296) (Int.negSucc 295) rfl
      let q13 := Oom.V c.dp
      have q14 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.ofNat 10000) (Int.negSucc 9999) rfl
      let q15 := Oom.V c.dT
      have q16 := Oom.fuse_right _ _ _ _ _ _ q14 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
      let q17 := Oom.V c.h
      have q18 := Oom.fuse_right _ _ _ _ _ _ q16 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q24 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
      have q25 := Oom.fuse_right _ _ _ _ _ _ q24 (Oom.V c.R) (Int.ofNat 3) (Int.ofNat 1) rfl
      have q26 := Oom.fuse_both _ _ _ _ _ _ q25 q11 (Int.negSucc 295) (Int.negSucc 3) (Int.negSucc 99) rfl
      have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 q13 (Int.negSucc 9999) (Int.ofNat 10000) rfl
      have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q32 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100) (Int.ofNat 99999999999999999999999999999999999999)
      have q33 := Oom.fuse_both _ _ _ _ _ _ q32 (Oom.V c.R) (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
      have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q11 (Int.negSucc 99) (Int.ofNat 1) rfl
      have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      let q37 := Oom.V (shield 1000000000000000000 * c.R0)
      have q39 := fun (q36 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q37 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R_lower c) (@Oom.Order.restore _ _ _ _
        (@Oom.Order.step _ _ q37 _ _ _ rfl) q36)
      have q40 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
      have q41 := Oom.fuse_left _ _ _ _ _ _ q40 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
      have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q43 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
      have q44 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q43
      have q45 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
      have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
      let q49 := Oom.V (shield 1000000000000000000 * c.M)
      have q51 := fun (q48 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q49 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R0_lower c) (@Oom.Order.restore _ _ _ _
        (@Oom.Order.step _ _ q49 _ _ _ rfl) q48)
      have q52 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
      have q56 := fun (q54 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (M_lower c)
        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q54)
      have q57 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
      have q58 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q57)
      have q59 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
      have q61 := Oom.fuse_pos _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q58
      have q62 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
      have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
      have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
      have q65 := Oom.fuse_neg _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q61
      have q66 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q56 q65)
      have q67 := Oom.fuse_pos _ _ _ _ _ _ q53 rfl rfl rfl true _ Oom.miss_zero q66
      have q68 := Oom.fuse_left _ _ _ _ _ _ q40 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
      have q69 := Oom.fuse_cancel _ _ _ _ _ _ q68 q49 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q70 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
      have q71 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q70
      have q72 := Oom.fuse_neg _ _ _ _ _ _ q71 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q67
      have q73 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q49 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
        (@shield_eq _)) q72
      have q74 := Oom.fuse_cancel _ _ _ _ _ _ q45 q49 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
      have q76 := Oom.fuse_pos _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q73)
      have q77 := Oom.fuse_left _ _ _ _ _ _ q10 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
      have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q70
      have q80 := Oom.fuse_neg _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q76
      have q81 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q51 q80)
      have q82 := Oom.fuse_pos _ _ _ _ _ _ q47 rfl rfl rfl true _ Oom.miss_zero q81
      have q83 := Oom.fuse_neg _ _ _ _ _ _ q44 rfl rfl rfl false false q82
      have q84 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q37 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
        (@shield_eq _)) q83
      have q85 := Oom.fuse_cancel _ _ _ _ _ _ q45 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
      have q87 := Oom.fuse_pos _ _ _ _ _ _ q86 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q84)
      have q88 := Oom.fuse_left _ _ _ _ _ _ q10 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
      have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q43
      have q91 := Oom.fuse_neg _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q87
      have q92 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q39 q91)
      have q93 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
      have q94 := Oom.fuse_cancel _ _ _ _ _ _ q93 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q95 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999)
      have q96 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q95
      have q97 := Oom.fuse_pos _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q92
      let q99 := Oom.V (shield 1000000000000000000 * c.dS)
      have q101 := fun (q98 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) q99 Oom.dotZ)))) => Oom.Laws.V_le _ _ (S_lower c) (@Oom.Order.restore _ _ _ _
        (@Oom.Order.step _ _ q99 q11 _ _ rfl) q98)
      have q102 := Oom.fuse_right _ _ _ _ _ _ q10 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
      have q103 := Oom.fuse_left _ _ _ _ _ _ q102 q99 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 q11 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q106 := Oom.fuse_right _ _ _ _ _ _ q40 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
      have q107 := Oom.fuse_left _ _ _ _ _ _ q106 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
      have q108 := Oom.fuse_cancel _ _ _ _ _ _ q107 q99 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q112 := fun (q110 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.R)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (dS_lower c)
        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q110)
      have q113 := Oom.fuse_right _ _ _ _ _ _ q10 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
      have q114 := Oom.fuse_left _ _ _ _ _ _ q113 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.negSucc 0) rfl
      have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q117 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.V c.R) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
      have q118 := Oom.fuse_cancel _ _ _ _ _ _ q117 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q120 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R)) (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))
        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
      have q121 := Oom.fuse_pos _ _ _ _ _ _ q119 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q120
      have q122 := Oom.fuse_neg _ _ _ _ _ _ q116 rfl rfl rfl false false q121
      have q123 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q112 q122)
      have q124 := Oom.fuse_cancel _ _ _ _ _ _ q117 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q126 := Oom.fuse_pos _ _ _ _ _ _ q125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q123
      have q127 := Oom.fuse_neg _ _ _ _ _ _ q109 rfl rfl rfl false false q126
      have q128 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q99 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
        (shield_eq 1000000000000000000)) q127
      have q129 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.V c.R) (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
      have q130 := Oom.fuse_cancel _ _ _ _ _ _ q129 q99 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q132 := Oom.fuse_pos _ _ _ _ _ _ q131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q128)
      have q133 := Oom.fuse_neg _ _ _ _ _ _ q105 rfl rfl rfl false false q132
      have q134 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q101 q133)
      have q135 := Oom.fuse_pos _ _ _ _ _ _ q35 rfl rfl rfl true _ q97 q134
      have q136 := Oom.fuse_right _ _ _ _ _ _ q10 (Oom.V c.R) (Int.ofNat 3) (Int.negSucc 2) rfl
      have q137 := Oom.fuse_right _ _ _ _ _ _ q136 q11 (Int.negSucc 3) (Int.ofNat 4) rfl
      have q138 := Oom.fuse_right _ _ _ _ _ _ q137 q13 (Int.ofNat 10000) (Int.negSucc 9999) rfl
      have q139 := Oom.fuse_right _ _ _ _ _ _ q138 q15 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q140 := Oom.fuse_right _ _ _ _ _ _ q139 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q141 := Oom.fuse_left _ _ _ _ _ _ q140 (Oom.L q1) (Int.ofNat 1) (Int.ofNat 1) rfl
      have q144 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.V c.R) (Int.negSucc 2) (Int.ofNat 3) rfl
      have q145 := Oom.fuse_cancel _ _ _ _ _ _ q144 q11 (Int.ofNat 4) (Int.negSucc 3) rfl
      have q146 := Oom.fuse_cancel _ _ _ _ _ _ q145 q13 (Int.negSucc 9999) (Int.ofNat 10000) rfl
      have q147 := Oom.fuse_cancel _ _ _ _ _ _ q146 q15 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q148 := Oom.fuse_cancel _ _ _ _ _ _ q147 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q149 := Oom.fuse_cancel _ _ _ _ _ _ q148 (Oom.L q1) (Int.ofNat 1) (Int.negSucc 0) rfl
      have q150 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q151 := Oom.Laws.L_leRow _ _ (Oom.eq_le q1 _ (@Eq.refl ℕ (c.r ^ 3 * c.E :)))
      have q152 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.r ^ 3 * c.E :))
      let q153 := Oom.L (c.r ^ 3 * c.E)
      let q154 := Oom.L (c.r ^ 3)
      let q155 := Oom.L c.E
      have q156 := Oom.fuse_left _ _ _ _ _ _ q140 q155 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q157 := Oom.fuse_left _ _ _ _ _ _ q156 q154 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
      have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 q153 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q160 := Oom.fuse_left _ _ _ _ _ _ q144 q11 (Int.ofNat 4) (Int.ofNat 4) rfl
      have q161 := Oom.fuse_left _ _ _ _ _ _ q160 q13 (Int.negSucc 9999) (Int.negSucc 9999) rfl
      have q162 := Oom.fuse_left _ _ _ _ _ _ q161 q15 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q163 := Oom.fuse_left _ _ _ _ _ _ q162 q17 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q164 := Oom.fuse_left _ _ _ _ _ _ q163 q155 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q165 := Oom.fuse_cancel _ _ _ _ _ _ q164 q154 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q166 := Oom.fuse_both _ _ _ _ _ _ q165 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q167 := Oom.fuse_cancel _ _ _ _ _ _ q45 q11 (Int.ofNat 4) (Int.negSucc 3) rfl
      have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 q13 (Int.negSucc 9999) (Int.ofNat 10000) rfl
      have q169 := Oom.fuse_cancel _ _ _ _ _ _ q168 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 q17 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q171 := Oom.fuse_cancel _ _ _ _ _ _ q170 q155 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q173 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.negSucc 3) (Int.ofNat 4) rfl
      have q174 := Oom.fuse_right _ _ _ _ _ _ q173 q13 (Int.ofNat 10000) (Int.negSucc 9999) rfl
      have q175 := Oom.fuse_right _ _ _ _ _ _ q174 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q176 := Oom.fuse_right _ _ _ _ _ _ q175 q17 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      let q177 := Oom.L (c.T * c.P)
      have q178 := Oom.fuse_left _ _ _ _ _ _ q176 q177 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q179 := Oom.fuse_cancel _ _ _ _ _ _ q178 q155 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q180 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      let q182 := Oom.L c.P
      let q183 := Oom.L c.T
      let q185 := Oom.dot (Int.negSucc 0) q177 Oom.dotZ
      have q186 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.T * c.P))
      have q188 := fun (q181 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q177 (Oom.dot (Int.ofNat 1) q182 (Oom.dot (Int.ofNat 1) q183 Oom.dotZ))))) (q184 : Oom.Miss false (Oom.dot
        (Int.negSucc 0) Oom.dotU q185)) => And.left q186 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q177 _ _ _ (@Oom.Order.step _ _ q183 q182 _ _ rfl) rfl) q181) q184
      have q189 := Oom.fuse_left _ _ _ _ _ _ q175 q183 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q190 := Oom.fuse_right _ _ _ _ _ _ q189 q17 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q191 := Oom.fuse_left _ _ _ _ _ _ q190 q182 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
      have q192 := Oom.fuse_cancel _ _ _ _ _ _ q191 q177 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q194 := Oom.fuse_left _ _ _ _ _ _ q168 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q195 := Oom.fuse_left _ _ _ _ _ _ q194 q183 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
      have q196 := Oom.fuse_cancel _ _ _ _ _ _ q195 q17 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 q182 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q199 := Oom.fuse_right _ _ _ _ _ _ q10 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q200 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.ofNat 1) rfl
      have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 q183 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q203 := Oom.fuse_cancel _ _ _ _ _ _ q45 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q204 := Oom.fuse_cancel _ _ _ _ _ _ q203 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.negSucc 0) rfl
      have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q206 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dT :))
      have q207 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.ofNat 1) q15 Oom.dotZ)) :) q206
      have q208 := Oom.fuse_pos _ _ _ _ _ _ q205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q207
      have q209 := Oom.fuse_neg _ _ _ _ _ _ q202 rfl rfl rfl false false q208
      have q210 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q183 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (T_eq c))) q209
      have q211 := Oom.fuse_cancel _ _ _ _ _ _ q203 q183 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q213 := Oom.fuse_pos _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q210)
      let q214 := 2 ^ c.h
      let q215 := Oom.L (q214 * c.h / c.s ^ 4)
      have q216 := Oom.fuse_right _ _ _ _ _ _ q174 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q217 := Oom.fuse_left _ _ _ _ _ _ q216 q215 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
      have q218 := Oom.fuse_cancel _ _ _ _ _ _ q217 q182 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      let q221 := Oom.L (c.s ^ 4)
      let q222 := Oom.L (q214 * c.h)
      let q224 := Oom.dot (Int.negSucc 0) q215 Oom.dotZ
      have q226 := fun (q220 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q215 (Oom.dot (Int.negSucc 0) q221 (Oom.dot (Int.ofNat 1) q222 Oom.dotZ))))) (q223 : Oom.Miss false (Oom.dot
        (Int.negSucc 0) Oom.dotU q224)) => And.left (@Oom.Laws.L_div_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q215 _ _ _ (@Oom.Order.step _ _ q222 q221 _ _ rfl) rfl) q220) q223
      have q227 := Oom.fuse_left _ _ _ _ _ _ q216 q222 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q228 := Oom.fuse_left _ _ _ _ _ _ q227 q221 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q229 := Oom.fuse_cancel _ _ _ _ _ _ q228 q215 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q230 := Oom.fuse_both _ _ _ _ _ _ q229 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q231 := Oom.fuse_left _ _ _ _ _ _ q167 q13 (Int.negSucc 9999) (Int.negSucc 9999) rfl
      have q232 := Oom.fuse_left _ _ _ _ _ _ q231 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q233 := Oom.fuse_left _ _ _ _ _ _ q232 q222 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
      have q234 := Oom.fuse_cancel _ _ _ _ _ _ q233 q221 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q236 := Oom.fuse_cancel _ _ _ _ _ _ q45 q13 (Int.negSucc 9999) (Int.ofNat 10000) rfl
      have q237 := Oom.fuse_cancel _ _ _ _ _ _ q236 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q238 := Oom.fuse_cancel _ _ _ _ _ _ q237 q222 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q239 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      let q241 := Oom.L c.h
      let q243 := Oom.dot (Int.negSucc 0) q222 Oom.dotZ
      have q244 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q214 * c.h))
      have q246 := fun (q240 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q222 (Oom.dot (Int.ofNat 1) q241 (Oom.dot (Int.ofNat 1) (Oom.L q214) Oom.dotZ))))) (q242 : Oom.Miss false (Oom.dot
        (Int.negSucc 0) Oom.dotU q243)) => And.left q244 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q222 _ _ _ (@Oom.Order.step _ _ _ q241 _ _ rfl) rfl) q240) q242
      have q247 := Oom.fuse_right _ _ _ _ _ _ q10 q13 (Int.ofNat 10000) (Int.negSucc 9999) rfl
      have q248 := Oom.fuse_right _ _ _ _ _ _ q247 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q249 := Oom.fuse_left _ _ _ _ _ _ q248 (Oom.L q214) (Int.ofNat 1) (Int.ofNat 1) rfl
      have q250 := Oom.fuse_left _ _ _ _ _ _ q249 q241 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
      have q251 := Oom.fuse_cancel _ _ _ _ _ _ q250 q222 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q253 := Oom.fuse_left _ _ _ _ _ _ q236 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q254 := Oom.fuse_left _ _ _ _ _ _ q253 (Oom.L q214) (Int.ofNat 1) (Int.ofNat 1) rfl
      have q255 := Oom.fuse_cancel _ _ _ _ _ _ q254 q241 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q256 := Oom.fuse_both _ _ _ _ _ _ q255 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q257 := Oom.fuse_cancel _ _ _ _ _ _ q45 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q258 := Oom.fuse_cancel _ _ _ _ _ _ q257 (Oom.L q214) (Int.ofNat 1) (Int.negSucc 0) rfl
      have q259 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q260 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q214) (Oom.dot (Int.ofNat 1) q17 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q214))
      have q261 := Oom.fuse_pos _ _ _ _ _ _ q259 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q260
      have q262 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
      have q263 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
      have q264 := Oom.fuse_right _ _ _ _ _ _ q263 q13 (Int.ofNat 10000) (Int.negSucc 0) rfl
      have q265 := Oom.fuse_left _ _ _ _ _ _ q264 (Oom.L c.p) (Int.ofNat 10000) (Int.ofNat 1) rfl
      let q266 := Oom.L (c.p ^ shield 10000)
      have q267 := Oom.fuse_cancel _ _ _ _ _ _ q265 q266 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q268 := Oom.fuse_both _ _ _ _ _ _ q267 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q269 := Oom.fuse_right _ _ _ _ _ _ q10 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q270 := Oom.fuse_left _ _ _ _ _ _ q269 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
      have q271 := Oom.fuse_cancel _ _ _ _ _ _ q270 (Oom.L c.p) (Int.negSucc 0) (Int.negSucc 0) rfl
      have q272 := Oom.fuse_both _ _ _ _ _ _ q271 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q273 := Oom.fuse_cancel _ _ _ _ _ _ q45 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q274 := Oom.fuse_cancel _ _ _ _ _ _ q273 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
      have q275 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q276 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
      have q277 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q13 Oom.dotZ)) :) q276
      have q278 := Oom.fuse_pos _ _ _ _ _ _ q275 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q277
      have q279 := Oom.fuse_neg _ _ _ _ _ _ q272 rfl rfl rfl false false q278
      have q280 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.p) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (p_eq c))) q279
      have q281 := Oom.fuse_cancel _ _ _ _ _ _ q273 (Oom.L c.p) (Int.ofNat 1) (Int.negSucc 0) rfl
      have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q283 := Oom.fuse_pos _ _ _ _ _ _ q282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q280)
      have q284 := Oom.fuse_neg _ _ _ _ _ _ q268 rfl rfl rfl false false q283
      have q285 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
      have q286 := Oom.fuse_right _ _ _ _ _ _ q285 q11 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
      have q287 := Oom.fuse_cancel _ _ _ _ _ _ q286 q13 (Int.negSucc 9999) (Int.ofNat 1) rfl
      have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q289 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
      have q290 := Oom.fuse_right _ _ _ _ _ _ q289 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) rfl
      have q291 := Oom.fuse_cancel _ _ _ _ _ _ q290 q11 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q293 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000)
        (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
      have q294 := Oom.fuse_cancel _ _ _ _ _ _ q293 (Oom.V c.R) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q295 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
      have q296 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q295
      have q297 := Oom.fuse_pos _ _ _ _ _ _ q296 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q92
      have q298 := Oom.fuse_pos _ _ _ _ _ _ q292 rfl rfl rfl true _ q297 q134
      have q301 := fun (q299 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q13 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (dp_lower c)
        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q13 _ _ rfl) q299)
      have q302 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
      have q303 := Oom.fuse_left _ _ _ _ _ _ q302 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
      have q304 := Oom.fuse_cancel _ _ _ _ _ _ q303 q13 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q306 := Oom.fuse_cancel _ _ _ _ _ _ q45 q11 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
      have q307 := Oom.fuse_cancel _ _ _ _ _ _ q306 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q309 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q11 Oom.dotZ)))
        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
      have q310 := Oom.fuse_pos _ _ _ _ _ _ q308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q309
      have q311 := Oom.fuse_neg _ _ _ _ _ _ q305 rfl rfl rfl false false q310
      have q312 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q301 q311)
      have q313 := Oom.fuse_pos _ _ _ _ _ _ q288 rfl rfl rfl true _ q298 q312
      have q314 := Oom.fuse_cancel _ _ _ _ _ _ q247 q266 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q315 := Oom.fuse_both _ _ _ _ _ _ q314 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
      have q316 := Oom.fuse_neg _ _ _ _ _ _ q315 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q313
      let q317 := Oom.dot (Int.negSucc 0) q266 Oom.dotZ
      have q318 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q266 (Oom.dot (Int.ofNat 10000) (Oom.L c.p) Oom.dotZ)))) (Oom.Miss false (Oom.dot
        (Int.negSucc 0) Oom.dotU q317)) _ q262 q284 q316
      have q319 := Oom.fuse_cancel _ _ _ _ _ _ q236 q266 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q321 := Oom.fuse_pos _ _ _ _ _ _ q320 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q318)
      have q322 := Oom.fuse_left _ _ _ _ _ _ q247 q266 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 q241 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q325 := Oom.fuse_neg _ _ _ _ _ _ q324 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q321
      have q326 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q241 (Oom.dot (Int.ofNat 1) q266 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (h_eq c))) q325
      have q327 := Oom.fuse_pos _ _ _ _ _ _ q256 rfl rfl rfl true _ q261 (Oom.FM.Forward.toHolds _ _ q326)
      have q328 := Oom.fuse_neg _ _ _ _ _ _ q252 rfl rfl rfl false false q327
      have q329 := Oom.fuse_left _ _ _ _ _ _ q45 q13 (Int.negSucc 9999) (Int.negSucc 9999) rfl
      have q330 := Oom.fuse_right _ _ _ _ _ _ q329 q15 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
      have q331 := Oom.fuse_cancel _ _ _ _ _ _ q330 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q333 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
      have q334 := Oom.fuse_both _ _ _ _ _ _ q333 q13 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
      have q335 := Oom.fuse_cancel _ _ _ _ _ _ q334 q15 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q337 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
      have q338 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999)
      have q339 := Oom.fuse_right _ _ _ _ _ _ q337 q11 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q338
      have q340 := Oom.fuse_cancel _ _ _ _ _ _ q339 q13 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q342 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000) (Int.ofNat 1)
      have q343 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999)
      have q344 := Oom.fuse_right _ _ _ _ _ _ q342 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999)
        (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999) q343
      have q345 := Oom.fuse_cancel _ _ _ _ _ _ q344 q11 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q346 := Oom.fuse_both _ _ _ _ _ _ q345 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q347 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000)
        (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
      have q348 := Oom.fuse_cancel _ _ _ _ _ _ q347 (Oom.V c.R) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q349 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
      have q350 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q349
      have q351 := Oom.fuse_pos _ _ _ _ _ _ q350 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q92
      have q352 := Oom.fuse_pos _ _ _ _ _ _ q346 rfl rfl rfl true _ q351 q134
      have q353 := Oom.fuse_pos _ _ _ _ _ _ q341 rfl rfl rfl true _ q352 q312
      let q355 := Oom.V (shield 1000000000000000000 * c.dJ)
      have q357 := fun (q354 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q15 (Oom.dot (Int.negSucc 0) q355 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dT_lower c) (@Oom.Order.restore _ _ _ _
        (@Oom.Order.step _ _ q355 q15 _ _ rfl) q354)
      have q358 := Oom.fuse_right _ _ _ _ _ _ q10 q13 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
      have q359 := Oom.fuse_left _ _ _ _ _ _ q358 q355 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q360 := Oom.fuse_cancel _ _ _ _ _ _ q359 q15 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q361 := Oom.fuse_both _ _ _ _ _ _ q360 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q362 := Oom.fuse_right _ _ _ _ _ _ q40 q13 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
      have q363 := Oom.fuse_left _ _ _ _ _ _ q362 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
      have q364 := Oom.fuse_cancel _ _ _ _ _ _ q363 q355 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q365 := Oom.fuse_both _ _ _ _ _ _ q364 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q368 := fun (q366 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (dJ_lower c)
        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q366)
      have q369 := Oom.fuse_right _ _ _ _ _ _ q10 q13 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
      have q370 := Oom.fuse_left _ _ _ _ _ _ q369 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
      have q371 := Oom.fuse_cancel _ _ _ _ _ _ q370 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q372 := Oom.fuse_both _ _ _ _ _ _ q371 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q373 := Oom.fuse_cancel _ _ _ _ _ _ q45 q13 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
      have q374 := Oom.fuse_cancel _ _ _ _ _ _ q373 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q375 := Oom.fuse_both _ _ _ _ _ _ q374 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q376 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q13 Oom.dotZ)))
        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
      have q377 := Oom.fuse_pos _ _ _ _ _ _ q375 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q376
      have q378 := Oom.fuse_neg _ _ _ _ _ _ q372 rfl rfl rfl false false q377
      have q379 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q368 q378)
      have q380 := Oom.fuse_cancel _ _ _ _ _ _ q373 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q382 := Oom.fuse_pos _ _ _ _ _ _ q381 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q379
      have q383 := Oom.fuse_neg _ _ _ _ _ _ q365 rfl rfl rfl false false q382
      have q384 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q355 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
        (shield_eq 1000000000000000000)) q383
      have q385 := Oom.fuse_cancel _ _ _ _ _ _ q45 q13 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
      have q386 := Oom.fuse_cancel _ _ _ _ _ _ q385 q355 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q388 := Oom.fuse_pos _ _ _ _ _ _ q387 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q384)
      have q389 := Oom.fuse_neg _ _ _ _ _ _ q361 rfl rfl rfl false false q388
      have q390 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q357 q389)
      have q391 := Oom.fuse_pos _ _ _ _ _ _ q336 rfl rfl rfl true _ q353 q390
      have q394 := fun (q392 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dT)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (h_lower c)
        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q17 _ _ rfl) q392)
      have q395 := Oom.fuse_right _ _ _ _ _ _ q10 q15 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
      have q396 := Oom.fuse_left _ _ _ _ _ _ q395 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.negSucc 0) rfl
      have q397 := Oom.fuse_cancel _ _ _ _ _ _ q396 q17 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q398 := Oom.fuse_both _ _ _ _ _ _ q397 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q399 := Oom.fuse_cancel _ _ _ _ _ _ q45 q15 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
      have q400 := Oom.fuse_cancel _ _ _ _ _ _ q399 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q401 := Oom.fuse_both _ _ _ _ _ _ q400 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q402 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dT)) (Oom.dot (Int.negSucc 999999999999999999) q15 Oom.dotZ)))
        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
      have q403 := Oom.fuse_pos _ _ _ _ _ _ q401 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q402
      have q404 := Oom.fuse_neg _ _ _ _ _ _ q398 rfl rfl rfl false false q403
      have q405 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q394 q404)
      have q406 := Oom.fuse_pos _ _ _ _ _ _ q332 rfl rfl rfl true _ q391 q405
      have q407 := Oom.fuse_cancel _ _ _ _ _ _ q248 q222 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q408 := Oom.fuse_both _ _ _ _ _ _ q407 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q409 := Oom.fuse_neg _ _ _ _ _ _ q408 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q406
      have q410 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q246 q328 q409)
      have q411 := Oom.fuse_pos _ _ _ _ _ _ q239 rfl rfl rfl true _ Oom.miss_zero q410
      have q412 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
      have q413 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
      have q414 := Oom.fuse_right _ _ _ _ _ _ q413 q11 (Int.negSucc 3) (Int.ofNat 1) rfl
      let q415 := Oom.L c.s
      have q416 := Oom.fuse_left _ _ _ _ _ _ q414 q415 (Int.negSucc 3) (Int.negSucc 0) rfl
      have q417 := Oom.fuse_cancel _ _ _ _ _ _ q416 q221 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q421 := fun (q419 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q415 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (s_eq c)))
        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q415 _ _ rfl) q419)
      have q422 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q423 := Oom.fuse_left _ _ _ _ _ _ q422 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.negSucc 0) rfl
      have q424 := Oom.fuse_cancel _ _ _ _ _ _ q423 q415 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q425 := Oom.fuse_both _ _ _ _ _ _ q424 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q426 := Oom.fuse_cancel _ _ _ _ _ _ q45 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q427 := Oom.fuse_cancel _ _ _ _ _ _ q426 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q428 := Oom.fuse_both _ _ _ _ _ _ q427 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q429 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
      have q430 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) q11 Oom.dotZ)) :) q429
      have q431 := Oom.fuse_pos _ _ _ _ _ _ q428 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q430
      have q432 := Oom.fuse_neg _ _ _ _ _ _ q425 rfl rfl rfl false false q431
      have q433 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q421 q432)
      have q434 := Oom.fuse_cancel _ _ _ _ _ _ q426 q415 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q435 := Oom.fuse_both _ _ _ _ _ _ q434 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q436 := Oom.fuse_pos _ _ _ _ _ _ q435 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q433
      have q437 := Oom.fuse_neg _ _ _ _ _ _ q418 rfl rfl rfl false false q436
      have q438 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q221 (Oom.dot (Int.negSucc 3) q415 Oom.dotZ)))) _ q412 q437
      have q439 := Oom.fuse_pos _ _ _ _ _ _ q235 rfl rfl rfl true _ q411 (Oom.FM.Forward.toHolds _ _ q438)
      have q440 := Oom.fuse_neg _ _ _ _ _ _ q230 rfl rfl rfl false false q439
      have q441 := Oom.fuse_left _ _ _ _ _ _ q45 q11 (Int.ofNat 4) (Int.ofNat 4) rfl
      have q442 := Oom.fuse_left _ _ _ _ _ _ q441 q13 (Int.negSucc 9999) (Int.negSucc 9999) rfl
      have q443 := Oom.fuse_right _ _ _ _ _ _ q442 q15 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
      have q444 := Oom.fuse_cancel _ _ _ _ _ _ q443 q17 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q445 := Oom.fuse_both _ _ _ _ _ _ q444 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
      have q446 := Oom.fuse_left _ _ _ _ _ _ q333 q11 (Int.ofNat 4) (Int.ofNat 4) rfl
      have q447 := Oom.fuse_both _ _ _ _ _ _ q446 q13 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
      have q448 := Oom.fuse_cancel _ _ _ _ _ _ q447 q15 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q449 := Oom.fuse_both _ _ _ _ _ _ q448 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q450 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
      have q451 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999)
      have q452 := Oom.fuse_right _ _ _ _ _ _ q450 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999)
        (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) q451
      have q453 := Oom.fuse_cancel _ _ _ _ _ _ q452 q11 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q454 := Oom.fuse_both _ _ _ _ _ _ q453 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q455 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000)
        (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
      have q456 := Oom.fuse_cancel _ _ _ _ _ _ q455 (Oom.V c.R) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q457 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
      have q458 := Oom.fuse_both _ _ _ _ _ _ q456 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q457
      have q459 := Oom.fuse_pos _ _ _ _ _ _ q458 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q92
      have q460 := Oom.fuse_pos _ _ _ _ _ _ q454 rfl rfl rfl true _ q459 q134
      have q461 := Oom.fuse_both _ _ _ _ _ _ q337 q11 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
      have q462 := Oom.fuse_cancel _ _ _ _ _ _ q461 q13 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q463 := Oom.fuse_both _ _ _ _ _ _ q462 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q464 := Oom.fuse_pos _ _ _ _ _ _ q463 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q460 q312
      have q465 := Oom.fuse_pos _ _ _ _ _ _ q449 rfl rfl rfl true _ q464 q390
      have q466 := Oom.fuse_pos _ _ _ _ _ _ q445 rfl rfl rfl true _ q465 q405
      have q467 := Oom.fuse_cancel _ _ _ _ _ _ q216 q215 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q468 := Oom.fuse_both _ _ _ _ _ _ q467 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q469 := Oom.fuse_neg _ _ _ _ _ _ q468 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q466
      have q470 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q226 q440 q469)
      have q471 := Oom.fuse_cancel _ _ _ _ _ _ q168 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q472 := Oom.fuse_cancel _ _ _ _ _ _ q471 q215 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q473 := Oom.fuse_both _ _ _ _ _ _ q472 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q474 := Oom.fuse_pos _ _ _ _ _ _ q473 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q470
      have q475 := Oom.fuse_neg _ _ _ _ _ _ q219 rfl rfl rfl false false q474
      have q476 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q182 (Oom.dot (Int.ofNat 1) q215 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@P_eq c))) q475
      have q477 := Oom.fuse_pos _ _ _ _ _ _ q198 rfl rfl rfl true _ q213 (Oom.FM.Forward.toHolds _ _ q476)
      have q478 := Oom.fuse_neg _ _ _ _ _ _ q193 rfl rfl rfl false false q477
      have q479 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
      have q480 := Oom.fuse_left _ _ _ _ _ _ q479 q11 (Int.ofNat 4) (Int.ofNat 4) rfl
      have q481 := Oom.fuse_both _ _ _ _ _ _ q480 q13 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
      have q482 := Oom.fuse_cancel _ _ _ _ _ _ q481 q15 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q483 := Oom.fuse_both _ _ _ _ _ _ q482 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
      have q484 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000) (Int.ofNat 1)
      have q485 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995)
      have q486 := Oom.fuse_both _ _ _ _ _ _ q484 q11 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q485
      have q487 := Oom.fuse_cancel _ _ _ _ _ _ q486 q13 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q488 := Oom.fuse_both _ _ _ _ _ _ q487 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q489 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
      have q490 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999)
      have q491 := Oom.fuse_right _ _ _ _ _ _ q489 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999)
        (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) q490
      have q492 := Oom.fuse_cancel _ _ _ _ _ _ q491 q11 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q493 := Oom.fuse_both _ _ _ _ _ _ q492 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q494 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000)
        (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
      have q495 := Oom.fuse_cancel _ _ _ _ _ _ q494 (Oom.V c.R) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q496 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
      have q497 := Oom.fuse_both _ _ _ _ _ _ q495 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q496
      have q498 := Oom.fuse_pos _ _ _ _ _ _ q497 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q92
      have q499 := Oom.fuse_pos _ _ _ _ _ _ q493 rfl rfl rfl true _ q498 q134
      have q500 := Oom.fuse_pos _ _ _ _ _ _ q488 rfl rfl rfl true _ q499 q312
      have q501 := Oom.fuse_pos _ _ _ _ _ _ q483 rfl rfl rfl true _ q500 q390
      have q502 := Oom.fuse_both _ _ _ _ _ _ q442 q15 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
      have q503 := Oom.fuse_cancel _ _ _ _ _ _ q502 q17 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q504 := Oom.fuse_both _ _ _ _ _ _ q503 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q505 := Oom.fuse_pos _ _ _ _ _ _ q504 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q501 q405
      have q506 := Oom.fuse_cancel _ _ _ _ _ _ q176 q177 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q507 := Oom.fuse_both _ _ _ _ _ _ q506 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q508 := Oom.fuse_neg _ _ _ _ _ _ q507 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q505
      have q509 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q188 q478 q508)
      have q510 := Oom.fuse_cancel _ _ _ _ _ _ q170 q177 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q511 := Oom.fuse_both _ _ _ _ _ _ q510 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q512 := Oom.fuse_pos _ _ _ _ _ _ q511 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q509
      have q513 := Oom.fuse_neg _ _ _ _ _ _ q180 rfl rfl rfl false false q512
      have q514 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q155 (Oom.dot (Int.ofNat 1) q177 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (E_eq c))) q513
      have q515 := Oom.fuse_pos _ _ _ _ _ _ q172 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q514)
      have q516 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r ^ 3 :)) _ (@Eq.refl ℕ 3) (@Eq.refl Bool true)
      have q517 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 3)
      have q518 := Oom.fuse_right _ _ _ _ _ _ q517 (Oom.V c.R) (Int.ofNat 3) (Int.negSucc 0) rfl
      have q519 := Oom.fuse_left _ _ _ _ _ _ q518 (Oom.L c.r) (Int.ofNat 3) (Int.ofNat 1) rfl
      have q520 := Oom.fuse_cancel _ _ _ _ _ _ q519 q154 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q521 := Oom.fuse_both _ _ _ _ _ _ q520 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q522 := Oom.fuse_right _ _ _ _ _ _ q10 (Oom.V c.R) (Int.ofNat 1) (Int.negSucc 0) rfl
      have q523 := Oom.fuse_left _ _ _ _ _ _ q522 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.ofNat 1) rfl
      have q524 := Oom.fuse_cancel _ _ _ _ _ _ q523 (Oom.L c.r) (Int.negSucc 0) (Int.negSucc 0) rfl
      have q525 := Oom.fuse_both _ _ _ _ _ _ q524 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q526 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q527 := Oom.fuse_cancel _ _ _ _ _ _ q526 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.negSucc 0) rfl
      have q528 := Oom.fuse_both _ _ _ _ _ _ q527 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q529 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R :))
      have q530 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) (Oom.dot (Int.ofNat 1) (Oom.V c.R) Oom.dotZ)) :) q529
      have q531 := Oom.fuse_pos _ _ _ _ _ _ q528 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q530
      have q532 := Oom.fuse_neg _ _ _ _ _ _ q525 rfl rfl rfl false false q531
      have q533 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.r) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (r_eq c))) q532
      have q534 := Oom.fuse_cancel _ _ _ _ _ _ q526 (Oom.L c.r) (Int.ofNat 1) (Int.negSucc 0) rfl
      have q535 := Oom.fuse_both _ _ _ _ _ _ q534 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q536 := Oom.fuse_pos _ _ _ _ _ _ q535 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q533)
      have q537 := Oom.fuse_neg _ _ _ _ _ _ q521 rfl rfl rfl false false q536
      have q538 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 3000000000000000000000000000000000000000000000000000001)
      have q539 := Oom.fuse_cancel _ _ _ _ _ _ q538 (Oom.V c.R) (Int.negSucc 2) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q540 := @Eq.refl ℤ (Int.negSucc 3000000000000000000000000000000000000000000000000000000)
      have q541 := Oom.fuse_both _ _ _ _ _ _ q539 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q540
      have q542 := Oom.fuse_pos _ _ _ _ _ _ q541 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q92
      have q543 := Oom.fuse_cancel _ _ _ _ _ _ q136 q154 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q544 := Oom.fuse_both _ _ _ _ _ _ q543 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
      have q545 := Oom.fuse_neg _ _ _ _ _ _ q544 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q542
      have q546 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q154 (Oom.dot (Int.ofNat 3) (Oom.L c.r) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
        (Int.negSucc 0) q154 Oom.dotZ))) _ q516 q537 q545
      have q547 := Oom.fuse_pos _ _ _ _ _ _ q166 rfl rfl rfl true _ q515 (Oom.FM.Forward.toHolds _ _ q546)
      have q548 := Oom.fuse_neg _ _ _ _ _ _ q159 rfl rfl rfl false false q547
      have q549 := Oom.fuse_left _ _ _ _ _ _ q45 (Oom.V c.R) (Int.negSucc 2) (Int.negSucc 2) rfl
      have q550 := Oom.fuse_left _ _ _ _ _ _ q549 q11 (Int.ofNat 4) (Int.ofNat 4) rfl
      have q551 := Oom.fuse_left _ _ _ _ _ _ q550 q13 (Int.negSucc 9999) (Int.negSucc 9999) rfl
      have q552 := Oom.fuse_both _ _ _ _ _ _ q551 q15 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
      have q553 := Oom.fuse_cancel _ _ _ _ _ _ q552 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q554 := Oom.fuse_both _ _ _ _ _ _ q553 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
      have q555 := Oom.fuse_left _ _ _ _ _ _ q479 (Oom.V c.R) (Int.negSucc 2) (Int.negSucc 2) rfl
      have q556 := Oom.fuse_left _ _ _ _ _ _ q555 q11 (Int.ofNat 4) (Int.ofNat 4) rfl
      have q557 := Oom.fuse_both _ _ _ _ _ _ q556 q13 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
      have q558 := Oom.fuse_cancel _ _ _ _ _ _ q557 q15 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q559 := Oom.fuse_both _ _ _ _ _ _ q558 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
      have q560 := Oom.fuse_left _ _ _ _ _ _ q484 (Oom.V c.R) (Int.negSucc 2) (Int.negSucc 2) rfl
      have q561 := Oom.fuse_both _ _ _ _ _ _ q560 q11 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q485
      have q562 := Oom.fuse_cancel _ _ _ _ _ _ q561 q13 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q563 := Oom.fuse_both _ _ _ _ _ _ q562 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q564 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000003)
        (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000003000000000000000000000000000000000000000000000000000001)
      have q565 := Oom.fuse_cancel _ _ _ _ _ _ q564 (Oom.V c.R) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000002) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q566 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000)
      have q567 := Oom.fuse_both _ _ _ _ _ _ q565 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q566
      have q568 := Oom.fuse_pos _ _ _ _ _ _ q567 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q92
      have q569 := Oom.fuse_both _ _ _ _ _ _ q489 (Oom.V c.R) (Int.negSucc 2) (Int.negSucc 999999999999999999999999999999999999)
        (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000002) rfl
      have q570 := Oom.fuse_cancel _ _ _ _ _ _ q569 q11 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q571 := Oom.fuse_both _ _ _ _ _ _ q570 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q572 := Oom.fuse_pos _ _ _ _ _ _ q571 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q568 q134
      have q573 := Oom.fuse_pos _ _ _ _ _ _ q563 rfl rfl rfl true _ q572 q312
      have q574 := Oom.fuse_pos _ _ _ _ _ _ q559 rfl rfl rfl true _ q573 q390
      have q575 := Oom.fuse_pos _ _ _ _ _ _ q554 rfl rfl rfl true _ q574 q405
      have q576 := Oom.fuse_cancel _ _ _ _ _ _ q140 q153 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q577 := Oom.fuse_both _ _ _ _ _ _ q576 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q578 := Oom.fuse_neg _ _ _ _ _ _ q577 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q575
      have q579 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q153 (Oom.dot (Int.ofNat 1) q154 (Oom.dot (Int.ofNat 1) q155 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
        (Oom.dot (Int.negSucc 0) q153 Oom.dotZ))) _ (And.left q152) q548 q578
      have q580 := Oom.fuse_cancel _ _ _ _ _ _ q148 q153 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q581 := Oom.fuse_both _ _ _ _ _ _ q580 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q582 := Oom.fuse_pos _ _ _ _ _ _ q581 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q579)
      have q583 := Oom.fuse_left _ _ _ _ _ _ q140 q153 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q584 := Oom.fuse_cancel _ _ _ _ _ _ q583 (Oom.L q1) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q585 := Oom.fuse_both _ _ _ _ _ _ q584 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q586 := Oom.fuse_neg _ _ _ _ _ _ q585 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q582
      have q587 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1) (Oom.dot (Int.ofNat 1) q153 Oom.dotZ)))) _ q151 q586
      have q588 := Oom.fuse_pos _ _ _ _ _ _ q150 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q587)
      have q593 := Oom.fuse_cancel _ _ _ _ _ _ q45 q11 (Int.negSucc 295) (Int.ofNat 296) rfl
      have q594 := Oom.fuse_cancel _ _ _ _ _ _ q593 q13 (Int.negSucc 9999) (Int.ofNat 10000) rfl
      have q595 := Oom.fuse_cancel _ _ _ _ _ _ q594 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q596 := Oom.fuse_cancel _ _ _ _ _ _ q595 q17 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      let q602 := Oom.L (c.E * c.s ^ shield 300)
      let q603 := Oom.L (c.s ^ shield 300)
      have q606 := fun (q601 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q602 (Oom.dot (Int.ofNat 1) q603 (Oom.dot (Int.ofNat 1) q155 Oom.dotZ))))) (q604 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
        (Oom.dot (Int.negSucc 0) q602 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q602 _ _ _ (@Oom.Order.step _ _ q155 q603 _ _ rfl) rfl) q601) q604
      have q607 := Oom.fuse_left _ _ _ _ _ _ q18 q155 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q608 := Oom.fuse_left _ _ _ _ _ _ q607 q603 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
      have q609 := Oom.fuse_cancel _ _ _ _ _ _ q608 q602 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q610 := Oom.fuse_both _ _ _ _ _ _ q609 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q611 := Oom.fuse_both _ _ _ _ _ _ q45 q11 (Int.negSucc 295) (Int.ofNat 300) (Int.ofNat 4) rfl
      have q612 := Oom.fuse_left _ _ _ _ _ _ q611 q13 (Int.negSucc 9999) (Int.negSucc 9999) rfl
      have q613 := Oom.fuse_left _ _ _ _ _ _ q612 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q614 := Oom.fuse_left _ _ _ _ _ _ q613 q17 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q615 := Oom.fuse_left _ _ _ _ _ _ q614 q155 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q616 := Oom.fuse_cancel _ _ _ _ _ _ q615 q603 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q617 := Oom.fuse_both _ _ _ _ _ _ q616 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q618 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ shield 300 :)) _ (shield_eq 300) (@Eq.refl Bool true)
      have q619 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 300)
      have q620 := Oom.fuse_right _ _ _ _ _ _ q619 q11 (Int.ofNat 300) (Int.negSucc 0) rfl
      have q621 := Oom.fuse_left _ _ _ _ _ _ q620 q415 (Int.ofNat 300) (Int.ofNat 1) rfl
      have q622 := Oom.fuse_cancel _ _ _ _ _ _ q621 q603 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q623 := Oom.fuse_both _ _ _ _ _ _ q622 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q624 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q625 := Oom.fuse_left _ _ _ _ _ _ q624 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.ofNat 1) rfl
      have q626 := Oom.fuse_cancel _ _ _ _ _ _ q625 q415 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q627 := Oom.fuse_both _ _ _ _ _ _ q626 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q628 := Oom.fuse_cancel _ _ _ _ _ _ q45 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q629 := Oom.fuse_cancel _ _ _ _ _ _ q628 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.negSucc 0) rfl
      have q630 := Oom.fuse_both _ _ _ _ _ _ q629 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q631 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
      have q632 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) (Oom.dot (Int.ofNat 1) q11 Oom.dotZ)) :) q631
      have q633 := Oom.fuse_pos _ _ _ _ _ _ q630 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q632
      have q634 := Oom.fuse_neg _ _ _ _ _ _ q627 rfl rfl rfl false false q633
      have q635 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q415 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (s_eq c))) q634
      have q636 := Oom.fuse_cancel _ _ _ _ _ _ q628 q415 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q637 := Oom.fuse_both _ _ _ _ _ _ q636 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q638 := Oom.fuse_pos _ _ _ _ _ _ q637 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q635)
      have q639 := Oom.fuse_neg _ _ _ _ _ _ q623 rfl rfl rfl false false q638
      have q640 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 300) (Int.ofNat 1)
      have q641 := Oom.fuse_right _ _ _ _ _ _ q640 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 299999999999999999999999999999999999999) rfl
      have q642 := Oom.fuse_cancel _ _ _ _ _ _ q641 q11 (Int.negSucc 299) (Int.ofNat 1) rfl
      have q643 := Oom.fuse_both _ _ _ _ _ _ q642 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q644 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 300000000000000000000000000000000000000) (Int.ofNat 300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
      have q645 := Oom.fuse_cancel _ _ _ _ _ _ q644 (Oom.V c.R) (Int.negSucc 299999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q646 := @Eq.refl ℤ (Int.negSucc 300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
      have q647 := Oom.fuse_both _ _ _ _ _ _ q645 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q646
      have q648 := Oom.fuse_pos _ _ _ _ _ _ q647 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q92
      have q649 := Oom.fuse_pos _ _ _ _ _ _ q643 rfl rfl rfl true _ q648 q134
      have q650 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.ofNat 300) (Int.negSucc 299) rfl
      have q651 := Oom.fuse_cancel _ _ _ _ _ _ q650 q603 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q652 := Oom.fuse_both _ _ _ _ _ _ q651 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
      have q653 := Oom.fuse_neg _ _ _ _ _ _ q652 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q649
      have q654 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q603 (Oom.dot (Int.ofNat 300) q415 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
        (Int.negSucc 0) q603 Oom.dotZ))) _ q618 q639 q653
      have q655 := Oom.fuse_pos _ _ _ _ _ _ q617 rfl rfl rfl true _ q515 (Oom.FM.Forward.toHolds _ _ q654)
      have q656 := Oom.fuse_neg _ _ _ _ _ _ q610 rfl rfl rfl false false q655
      have q657 := Oom.fuse_left _ _ _ _ _ _ q45 q11 (Int.negSucc 295) (Int.negSucc 295) rfl
      have q658 := Oom.fuse_left _ _ _ _ _ _ q657 q13 (Int.negSucc 9999) (Int.negSucc 9999) rfl
      have q659 := Oom.fuse_both _ _ _ _ _ _ q658 q15 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
      have q660 := Oom.fuse_cancel _ _ _ _ _ _ q659 q17 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q661 := Oom.fuse_both _ _ _ _ _ _ q660 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
      have q662 := Oom.fuse_left _ _ _ _ _ _ q479 q11 (Int.negSucc 295) (Int.negSucc 295) rfl
      have q663 := Oom.fuse_both _ _ _ _ _ _ q662 q13 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
      have q664 := Oom.fuse_cancel _ _ _ _ _ _ q663 q15 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q665 := Oom.fuse_both _ _ _ _ _ _ q664 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q666 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000000000000000000296) (Int.ofNat 1)
      have q667 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000295999999999999999999999999999999999999)
      have q668 := Oom.fuse_right _ _ _ _ _ _ q666 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999)
        (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000295999999999999999999999999999999999999) q667
      have q669 := Oom.fuse_cancel _ _ _ _ _ _ q668 q11 (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000295) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q670 := Oom.fuse_both _ _ _ _ _ _ q669 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q671 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000000000000000000296000000000000000000000000000000000000)
        (Int.ofNat 1000000000000000001000000000000000000000000000000010000000000000000000296000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
      have q672 := Oom.fuse_cancel _ _ _ _ _ _ q671 (Oom.V c.R) (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000295999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q673 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000296000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
      have q674 := Oom.fuse_both _ _ _ _ _ _ q672 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q673
      have q675 := Oom.fuse_pos _ _ _ _ _ _ q674 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q92
      have q676 := Oom.fuse_pos _ _ _ _ _ _ q670 rfl rfl rfl true _ q675 q134
      have q677 := Oom.fuse_both _ _ _ _ _ _ q484 q11 (Int.negSucc 295) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000010000000000000000000295) rfl
      have q678 := Oom.fuse_cancel _ _ _ _ _ _ q677 q13 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q679 := Oom.fuse_both _ _ _ _ _ _ q678 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q680 := Oom.fuse_pos _ _ _ _ _ _ q679 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q676 q312
      have q681 := Oom.fuse_pos _ _ _ _ _ _ q665 rfl rfl rfl true _ q680 q390
      have q682 := Oom.fuse_pos _ _ _ _ _ _ q661 rfl rfl rfl true _ q681 q405
      have q683 := Oom.fuse_cancel _ _ _ _ _ _ q18 q602 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q684 := Oom.fuse_both _ _ _ _ _ _ q683 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q685 := Oom.fuse_neg _ _ _ _ _ _ q684 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q682
      have q686 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q606 q656 q685)
      have q687 := Oom.fuse_cancel _ _ _ _ _ _ q596 q602 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q688 := Oom.fuse_both _ _ _ _ _ _ q687 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q689 := Oom.fuse_pos _ _ _ _ _ _ q688 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q686
      have q690 := Oom.fuse_left _ _ _ _ _ _ q18 q602 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q691 := Oom.fuse_cancel _ _ _ _ _ _ q690 (Oom.L (fastExp c)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q692 := Oom.fuse_both _ _ _ _ _ _ q691 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q693 := Oom.fuse_neg _ _ _ _ _ _ q692 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q689
      have q694 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (fastExp c)) (Oom.dot (Int.ofNat 1) q602 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q693
      have q695 := Oom.fuse_cancel _ _ _ _ _ _ q596 (Oom.L (fastExp c)) (Int.ofNat 1) (Int.negSucc 0) rfl
      have q696 := Oom.fuse_both _ _ _ _ _ _ q695 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q697 := Oom.fuse_pos _ _ _ _ _ _ q696 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q694)
      have q698 := Oom.fuse_left _ _ _ _ _ _ q18 (Oom.L (fastExp c)) (Int.ofNat 1) (Int.ofNat 1) rfl
      have q708 := Oom.fuse_both _ _ _ _ _ _ q45 q11 (Int.ofNat 296) (Int.negSucc 395) (Int.negSucc 99) rfl
      have q709 := Oom.fuse_cancel _ _ _ _ _ _ q708 q13 (Int.ofNat 10000) (Int.negSucc 9999) rfl
      have q710 := Oom.fuse_cancel _ _ _ _ _ _ q709 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q711 := Oom.fuse_cancel _ _ _ _ _ _ q710 q17 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q714 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100) (Int.ofNat 1)
      have q715 := Oom.fuse_right _ _ _ _ _ _ q714 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 99999999999999999999999999999999999999) rfl
      have q716 := Oom.fuse_cancel _ _ _ _ _ _ q715 q11 (Int.negSucc 99) (Int.ofNat 1) rfl
      have q717 := Oom.fuse_both _ _ _ _ _ _ q716 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
      have q718 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000000000000000000000000000000000000) (Int.ofNat 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
      have q719 := Oom.fuse_cancel _ _ _ _ _ _ q718 (Oom.V c.R) (Int.negSucc 99999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q720 := @Eq.refl ℤ (Int.negSucc 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998)
      have q721 := Oom.fuse_both _ _ _ _ _ _ q719 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q720
      have q722 := Oom.fuse_pos _ _ _ _ _ _ q721 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q92
      have q723 := Oom.fuse_pos _ _ _ _ _ _ q717 rfl rfl rfl true _ q722 q134
      have q727 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.negSucc 395) (Int.ofNat 396) rfl
      have q728 := Oom.fuse_right _ _ _ _ _ _ q727 q13 (Int.negSucc 9999) (Int.ofNat 10000) rfl
      have q729 := Oom.fuse_right _ _ _ _ _ _ q728 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q730 := Oom.fuse_right _ _ _ _ _ _ q729 q17 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
      have q731 := Oom.fuse_left _ _ _ _ _ _ q730 (Oom.L (graphExp c)) (Int.negSucc 0) (Int.negSucc 0) rfl
      have q734 := Oom.fuse_cancel _ _ _ _ _ _ q45 q11 (Int.ofNat 396) (Int.negSucc 395) rfl
      have q735 := Oom.fuse_cancel _ _ _ _ _ _ q734 q13 (Int.ofNat 10000) (Int.negSucc 9999) rfl
      have q736 := Oom.fuse_cancel _ _ _ _ _ _ q735 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q737 := Oom.fuse_cancel _ _ _ _ _ _ q736 q17 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q738 := Oom.fuse_cancel _ _ _ _ _ _ q737 (Oom.L (graphExp c)) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q739 := Oom.fuse_both _ _ _ _ _ _ q738 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      let q741 := Oom.L (c.E * c.s ^ shield 400)
      have q743 := fun (q740 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (graphExp c)) (Oom.dot (Int.negSucc 0) q741 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _
        (@Oom.Order.step _ _ q741 _ _ _ rfl) q740)
      let q745 := Oom.L (c.s ^ shield 400)
      have q749 := fun (q744 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q741 (Oom.dot (Int.negSucc 0) q745 (Oom.dot (Int.negSucc 0) q155 Oom.dotZ))))) (q746 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
        (Oom.dot (Int.negSucc 0) q155 Oom.dotZ))) (q747 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q745 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q741 _ _ _
        (@Oom.Order.step _ _ q155 q745 _ _ rfl) rfl) q744) q746 q747
      have q750 := Oom.fuse_left _ _ _ _ _ _ q730 q155 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q751 := Oom.fuse_left _ _ _ _ _ _ q750 q745 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q752 := Oom.fuse_cancel _ _ _ _ _ _ q751 q741 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q753 := Oom.fuse_both _ _ _ _ _ _ q752 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q754 := Oom.fuse_both _ _ _ _ _ _ q45 q11 (Int.ofNat 396) (Int.negSucc 399) (Int.negSucc 3) rfl
      have q755 := Oom.fuse_left _ _ _ _ _ _ q754 q13 (Int.ofNat 10000) (Int.ofNat 10000) rfl
      have q756 := Oom.fuse_left _ _ _ _ _ _ q755 q15 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q757 := Oom.fuse_left _ _ _ _ _ _ q756 q17 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
      have q758 := Oom.fuse_left _ _ _ _ _ _ q757 q155 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q759 := Oom.fuse_cancel _ _ _ _ _ _ q758 q745 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q760 := Oom.fuse_both _ _ _ _ _ _ q759 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q761 := Oom.fuse_cancel _ _ _ _ _ _ q45 q11 (Int.negSucc 3) (Int.ofNat 4) rfl
      have q762 := Oom.fuse_cancel _ _ _ _ _ _ q761 q13 (Int.ofNat 10000) (Int.negSucc 9999) rfl
      have q763 := Oom.fuse_cancel _ _ _ _ _ _ q762 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q764 := Oom.fuse_cancel _ _ _ _ _ _ q763 q17 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q765 := Oom.fuse_cancel _ _ _ _ _ _ q764 q155 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q766 := Oom.fuse_both _ _ _ _ _ _ q765 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q769 := fun (q767 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q155 q185))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (E_eq c))) (@Oom.Order.restore _ _ _ _
        (@Oom.Order.step _ _ q177 q155 _ q185 rfl) q767)
      have q770 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.ofNat 4) (Int.negSucc 3) rfl
      have q771 := Oom.fuse_right _ _ _ _ _ _ q770 q13 (Int.negSucc 9999) (Int.ofNat 10000) rfl
      have q772 := Oom.fuse_right _ _ _ _ _ _ q771 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q773 := Oom.fuse_right _ _ _ _ _ _ q772 q17 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
      have q774 := Oom.fuse_left _ _ _ _ _ _ q773 q177 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q775 := Oom.fuse_cancel _ _ _ _ _ _ q774 q155 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q776 := Oom.fuse_both _ _ _ _ _ _ q775 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q781 := fun (q777 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q177 (Oom.dot (Int.negSucc 0) q182 (Oom.dot (Int.negSucc 0) q183 Oom.dotZ))))) (q778 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
        (Oom.dot (Int.negSucc 0) q183 Oom.dotZ))) (q779 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q182 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q177 _ _ _
        (@Oom.Order.step _ _ q183 q182 _ _ rfl) rfl) q777) q778 q779
      have q782 := Oom.fuse_left _ _ _ _ _ _ q772 q183 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q783 := Oom.fuse_right _ _ _ _ _ _ q782 q17 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
      have q784 := Oom.fuse_left _ _ _ _ _ _ q783 q182 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q785 := Oom.fuse_cancel _ _ _ _ _ _ q784 q177 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q786 := Oom.fuse_both _ _ _ _ _ _ q785 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q787 := Oom.fuse_left _ _ _ _ _ _ q762 q15 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q788 := Oom.fuse_left _ _ _ _ _ _ q787 q183 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q789 := Oom.fuse_cancel _ _ _ _ _ _ q788 q17 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q790 := Oom.fuse_cancel _ _ _ _ _ _ q789 q182 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q791 := Oom.fuse_both _ _ _ _ _ _ q790 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q794 := fun (q792 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q183 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (T_eq c)))
        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q183 _ _ rfl) q792)
      have q795 := Oom.fuse_right _ _ _ _ _ _ q10 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q796 := Oom.fuse_left _ _ _ _ _ _ q795 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.negSucc 0) rfl
      have q797 := Oom.fuse_cancel _ _ _ _ _ _ q796 q183 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q798 := Oom.fuse_both _ _ _ _ _ _ q797 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q799 := Oom.fuse_cancel _ _ _ _ _ _ q45 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q800 := Oom.fuse_cancel _ _ _ _ _ _ q799 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q801 := Oom.fuse_both _ _ _ _ _ _ q800 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q802 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT :))
      have q803 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.negSucc 0) q15 Oom.dotZ)) :) q802
      have q804 := Oom.fuse_pos _ _ _ _ _ _ q801 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q803
      have q805 := Oom.fuse_neg _ _ _ _ _ _ q798 rfl rfl rfl false false q804
      have q806 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q794 q805)
      have q807 := Oom.fuse_cancel _ _ _ _ _ _ q799 q183 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q808 := Oom.fuse_both _ _ _ _ _ _ q807 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q809 := Oom.fuse_pos _ _ _ _ _ _ q808 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q806
      have q812 := fun (q810 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q182 q224))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@P_eq c))) (@Oom.Order.restore _ _ _ _
        (@Oom.Order.step _ _ q215 q182 _ q224 rfl) q810)
      have q813 := Oom.fuse_right _ _ _ _ _ _ q771 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q814 := Oom.fuse_left _ _ _ _ _ _ q813 q215 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q815 := Oom.fuse_cancel _ _ _ _ _ _ q814 q182 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q816 := Oom.fuse_both _ _ _ _ _ _ q815 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      let q819 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q221 Oom.dotZ)
      have q820 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
      have q821 := Oom.binary_eq _ _ (p_eq c) (Binary.pow c.dp q820)
      have q822 := Oom.binary_eq _ _ (h_eq c) (Binary.pow (shield 10000) q821)
      have q823 := Binary.pow 4 (Oom.binary_eq _ _ (s_eq c) (Binary.pow c.S q820))
      have q825 := fun (q817 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q215 (Oom.dot (Int.ofNat 1) q221 q243)))) (q818 : Oom.Miss false q819) => Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul
        (Binary.pow c.h q820) q822) q823 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q215 _ _ _ (@Oom.Order.step _ _ q222 q221 _ q243 rfl) rfl) q817) q818
      have q826 := Oom.fuse_left _ _ _ _ _ _ q813 q222 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q827 := Oom.fuse_left _ _ _ _ _ _ q826 q221 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
      have q828 := Oom.fuse_cancel _ _ _ _ _ _ q827 q215 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q829 := Oom.fuse_both _ _ _ _ _ _ q828 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q830 := Oom.fuse_left _ _ _ _ _ _ q761 q13 (Int.ofNat 10000) (Int.ofNat 10000) rfl
      have q831 := Oom.fuse_left _ _ _ _ _ _ q830 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q832 := Oom.fuse_left _ _ _ _ _ _ q831 q222 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q833 := Oom.fuse_cancel _ _ _ _ _ _ q832 q221 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q834 := Oom.fuse_both _ _ _ _ _ _ q833 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q835 := Oom.fuse_cancel _ _ _ _ _ _ q45 q13 (Int.ofNat 10000) (Int.negSucc 9999) rfl
      have q836 := Oom.fuse_cancel _ _ _ _ _ _ q835 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q837 := Oom.fuse_cancel _ _ _ _ _ _ q836 q222 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q838 := Oom.fuse_both _ _ _ _ _ _ q837 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      let q840 := Oom.dot (Int.negSucc 0) (Oom.L q214) Oom.dotZ
      have q844 := fun (q839 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q222 (Oom.dot (Int.negSucc 0) q241 q840)))) (q841 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q840)) (q842 : Oom.Miss false (Oom.dot
        (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q241 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q222 _ _ _ (@Oom.Order.step _ _ _ q241 _ q840 rfl) rfl) q839) q841 q842
      have q845 := Oom.fuse_right _ _ _ _ _ _ q10 q13 (Int.negSucc 9999) (Int.ofNat 10000) rfl
      have q846 := Oom.fuse_right _ _ _ _ _ _ q845 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q847 := Oom.fuse_left _ _ _ _ _ _ q846 (Oom.L q214) (Int.negSucc 0) (Int.negSucc 0) rfl
      have q848 := Oom.fuse_left _ _ _ _ _ _ q847 q241 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q849 := Oom.fuse_cancel _ _ _ _ _ _ q848 q222 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q850 := Oom.fuse_both _ _ _ _ _ _ q849 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q851 := Oom.fuse_left _ _ _ _ _ _ q835 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q852 := Oom.fuse_left _ _ _ _ _ _ q851 (Oom.L q214) (Int.negSucc 0) (Int.negSucc 0) rfl
      have q853 := Oom.fuse_cancel _ _ _ _ _ _ q852 q241 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q854 := Oom.fuse_both _ _ _ _ _ _ q853 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q855 := Oom.fuse_cancel _ _ _ _ _ _ q45 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q856 := Oom.fuse_cancel _ _ _ _ _ _ q855 (Oom.L q214) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q857 := Oom.fuse_both _ _ _ _ _ _ q856 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q858 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q214) (Oom.dot (Int.negSucc 0) q17 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q214))
      have q859 := Oom.fuse_pos _ _ _ _ _ _ q857 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q858
      have q862 := fun (q860 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q241 q317))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (h_eq c))) (@Oom.Order.restore _ _ _ _
        (@Oom.Order.step _ _ q266 q241 _ q317 rfl) q860)
      have q863 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
      have q864 := Oom.fuse_right _ _ _ _ _ _ q263 q13 (Int.negSucc 9999) (Int.ofNat 1) rfl
      have q865 := Oom.fuse_left _ _ _ _ _ _ q864 (Oom.L c.p) (Int.negSucc 9999) (Int.negSucc 0) rfl
      have q866 := Oom.fuse_cancel _ _ _ _ _ _ q865 q266 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q867 := Oom.fuse_both _ _ _ _ _ _ q866 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q870 := fun (q868 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (p_eq c)))
        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q868)
      have q871 := Oom.fuse_right _ _ _ _ _ _ q10 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q872 := Oom.fuse_left _ _ _ _ _ _ q871 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
      have q873 := Oom.fuse_cancel _ _ _ _ _ _ q872 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) rfl
      have q874 := Oom.fuse_both _ _ _ _ _ _ q873 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q875 := Oom.fuse_cancel _ _ _ _ _ _ q45 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q876 := Oom.fuse_cancel _ _ _ _ _ _ q875 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q877 := Oom.fuse_both _ _ _ _ _ _ q876 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q878 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
      have q879 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q13 Oom.dotZ)) :) q878
      have q880 := Oom.fuse_pos _ _ _ _ _ _ q877 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q879
      have q881 := Oom.fuse_neg _ _ _ _ _ _ q874 rfl rfl rfl false false q880
      have q882 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q870 q881)
      have q883 := Oom.fuse_cancel _ _ _ _ _ _ q875 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q884 := Oom.fuse_both _ _ _ _ _ _ q883 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q885 := Oom.fuse_pos _ _ _ _ _ _ q884 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q882
      have q886 := Oom.fuse_neg _ _ _ _ _ _ q867 rfl rfl rfl false false q885
      have q887 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q266 (Oom.dot (Int.negSucc 9999) (Oom.L c.p) Oom.dotZ)))) _ q863 q886
      have q888 := Oom.fuse_cancel _ _ _ _ _ _ q835 q266 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q889 := Oom.fuse_both _ _ _ _ _ _ q888 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q890 := Oom.fuse_pos _ _ _ _ _ _ q889 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q887)
      have q891 := Oom.fuse_left _ _ _ _ _ _ q845 q266 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q892 := Oom.fuse_cancel _ _ _ _ _ _ q891 q241 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q893 := Oom.fuse_both _ _ _ _ _ _ q892 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q894 := Oom.fuse_neg _ _ _ _ _ _ q893 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q890
      have q895 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q862 q894)
      have q896 := Oom.fuse_pos _ _ _ _ _ _ q854 rfl rfl rfl true _ q859 q895
      have q897 := Oom.fuse_neg _ _ _ _ _ _ q850 rfl rfl rfl false false q896
      have q898 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
      have q899 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
      have q900 := Oom.fuse_right _ _ _ _ _ _ q898 q11 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q899
      have q901 := Oom.fuse_cancel _ _ _ _ _ _ q900 q13 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q902 := Oom.fuse_both _ _ _ _ _ _ q901 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q903 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
      have q904 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
      have q905 := Oom.fuse_right _ _ _ _ _ _ q903 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999)
        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q904
      have q906 := Oom.fuse_cancel _ _ _ _ _ _ q905 q11 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q907 := Oom.fuse_both _ _ _ _ _ _ q906 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q908 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
      have q909 := Oom.fuse_cancel _ _ _ _ _ _ q908 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q910 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
      have q911 := Oom.fuse_both _ _ _ _ _ _ q909 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q910
      have q912 := Oom.fuse_pos _ _ _ _ _ _ q911 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q92
      have q913 := Oom.fuse_pos _ _ _ _ _ _ q907 rfl rfl rfl false _ q912 q134
      have q914 := Oom.fuse_pos _ _ _ _ _ _ q902 rfl rfl rfl false _ q913 q312
      have q915 := Oom.fuse_right _ _ _ _ _ _ q333 q13 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
      have q916 := Oom.fuse_cancel _ _ _ _ _ _ q915 q15 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q917 := Oom.fuse_both _ _ _ _ _ _ q916 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q918 := Oom.fuse_pos _ _ _ _ _ _ q917 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q914 q390
      have q919 := Oom.fuse_right _ _ _ _ _ _ q45 q15 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
      have q920 := Oom.fuse_cancel _ _ _ _ _ _ q919 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q921 := Oom.fuse_both _ _ _ _ _ _ q920 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q922 := Oom.fuse_pos _ _ _ _ _ _ q921 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q918 q405
      have q923 := Oom.fuse_right _ _ _ _ _ _ q45 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q924 := Oom.fuse_cancel _ _ _ _ _ _ q923 (Oom.L q214) (Int.negSucc 0) (Int.ofNat 1) rfl
      have q925 := Oom.fuse_both _ _ _ _ _ _ q924 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
      have q926 := Oom.fuse_pos _ _ _ _ _ _ q925 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q922 q858
      let q927 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q222 (Oom.dot (Int.negSucc 0) q17 (Oom.dot (Int.negSucc 9999) q13 Oom.dotZ)))
      have q928 := Oom.FM.Forward.constImp (Oom.Miss false q927) _ q926
      have q929 := Oom.fuse_right _ _ _ _ _ _ q45 q13 (Int.negSucc 9999) (Int.negSucc 9999) rfl
      have q930 := Oom.fuse_cancel _ _ _ _ _ _ q929 q241 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q931 := Oom.fuse_both _ _ _ _ _ _ q930 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
      have q932 := Oom.fuse_pos _ _ _ _ _ _ q296 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q92
      have q933 := Oom.fuse_pos _ _ _ _ _ _ q292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q932 q134
      have q934 := Oom.fuse_pos _ _ _ _ _ _ q288 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q933 q312
      have q935 := Oom.fuse_pos _ _ _ _ _ _ q931 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q934 q895
      have q936 := Oom.FM.Forward.constImp (Oom.Miss false q927) _ q935
      have q937 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q844 q897 q928 q936)
      have q938 := Oom.fuse_pos _ _ _ _ _ _ q838 rfl rfl rfl true _ Oom.miss_zero q937
      have q939 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
      have q940 := Oom.fuse_right _ _ _ _ _ _ q413 q11 (Int.ofNat 4) (Int.negSucc 0) rfl
      have q941 := Oom.fuse_left _ _ _ _ _ _ q940 q415 (Int.ofNat 4) (Int.ofNat 1) rfl
      have q942 := Oom.fuse_cancel _ _ _ _ _ _ q941 q221 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q943 := Oom.fuse_both _ _ _ _ _ _ q942 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q944 := Oom.fuse_neg _ _ _ _ _ _ q943 rfl rfl rfl false false q638
      have q945 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
      have q946 := Oom.fuse_right _ _ _ _ _ _ q945 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999) rfl
      have q947 := Oom.fuse_cancel _ _ _ _ _ _ q946 q11 (Int.negSucc 3) (Int.ofNat 1) rfl
      have q948 := Oom.fuse_both _ _ _ _ _ _ q947 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q949 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
      have q950 := Oom.fuse_cancel _ _ _ _ _ _ q949 (Oom.V c.R) (Int.negSucc 3999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q951 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
      have q952 := Oom.fuse_both _ _ _ _ _ _ q950 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q951
      have q953 := Oom.fuse_pos _ _ _ _ _ _ q952 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q92
      have q954 := Oom.fuse_pos _ _ _ _ _ _ q948 rfl rfl rfl true _ q953 q134
      have q955 := Oom.fuse_cancel _ _ _ _ _ _ q770 q221 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q956 := Oom.fuse_both _ _ _ _ _ _ q955 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
      have q957 := Oom.fuse_neg _ _ _ _ _ _ q956 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q954
      have q958 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q221 (Oom.dot (Int.ofNat 4) q415 Oom.dotZ)))) (Oom.Miss false q819) _ q939 q944 q957
      have q959 := Oom.fuse_pos _ _ _ _ _ _ q834 rfl rfl rfl true _ q938 (Oom.FM.Forward.toHolds _ _ q958)
      have q960 := Oom.fuse_neg _ _ _ _ _ _ q829 rfl rfl rfl false false q959
      have q961 := Oom.fuse_right _ _ _ _ _ _ q45 q11 (Int.negSucc 3) (Int.negSucc 3) rfl
      have q962 := Oom.fuse_cancel _ _ _ _ _ _ q961 q221 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q963 := Oom.fuse_both _ _ _ _ _ _ q962 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
      have q964 := Oom.fuse_pos _ _ _ _ _ _ q952 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q92
      have q965 := Oom.fuse_pos _ _ _ _ _ _ q948 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q964 q134
      have q966 := Oom.fuse_pos _ _ _ _ _ _ q963 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q965 (Oom.FM.Forward.toHolds _ _ q438)
      let q967 := Oom.dot (Int.negSucc 9999) q13 (Oom.dot (Int.ofNat 4) q11 Oom.dotZ)
      have q968 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q215 (Oom.dot (Int.negSucc 0) q17 q967)))) _ q966
      have q969 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q825 q960 q968)
      have q970 := Oom.fuse_cancel _ _ _ _ _ _ q762 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
      have q971 := Oom.fuse_cancel _ _ _ _ _ _ q970 q215 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q972 := Oom.fuse_both _ _ _ _ _ _ q971 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q973 := Oom.fuse_pos _ _ _ _ _ _ q972 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q969
      have q974 := Oom.fuse_neg _ _ _ _ _ _ q816 rfl rfl rfl false false q973
      have q975 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q812 q974)
      have q976 := Oom.fuse_pos _ _ _ _ _ _ q791 rfl rfl rfl true _ q809 q975
      have q977 := Oom.fuse_neg _ _ _ _ _ _ q786 rfl rfl rfl false false q976
      have q978 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
      have q979 := Oom.fuse_right _ _ _ _ _ _ q978 q11 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
      have q980 := Oom.fuse_cancel _ _ _ _ _ _ q979 q13 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q981 := Oom.fuse_both _ _ _ _ _ _ q980 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q982 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
      have q983 := Oom.fuse_cancel _ _ _ _ _ _ q982 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q984 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
      have q985 := Oom.fuse_both _ _ _ _ _ _ q983 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q984
      have q986 := Oom.fuse_pos _ _ _ _ _ _ q985 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q92
      have q987 := Oom.fuse_right _ _ _ _ _ _ q898 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
      have q988 := Oom.fuse_cancel _ _ _ _ _ _ q987 q11 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q989 := Oom.fuse_both _ _ _ _ _ _ q988 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q990 := Oom.fuse_pos _ _ _ _ _ _ q989 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q986 q134
      have q991 := Oom.fuse_pos _ _ _ _ _ _ q981 rfl rfl rfl false _ q990 q312
      have q992 := Oom.fuse_right _ _ _ _ _ _ q45 q13 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
      have q993 := Oom.fuse_cancel _ _ _ _ _ _ q992 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q994 := Oom.fuse_both _ _ _ _ _ _ q993 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q995 := Oom.fuse_pos _ _ _ _ _ _ q994 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q991 q390
      have q996 := Oom.fuse_right _ _ _ _ _ _ q45 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q997 := Oom.fuse_cancel _ _ _ _ _ _ q996 q183 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q998 := Oom.fuse_both _ _ _ _ _ _ q997 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
      have q999 := Oom.fuse_pos _ _ _ _ _ _ q998 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q995 q806
      let q1000 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q177 (Oom.dot (Int.negSucc 0) q17 (Oom.dot (Int.negSucc 0) q15 q967)))
      have q1001 := Oom.FM.Forward.constImp (Oom.Miss false q1000) _ q999
      have q1002 := Oom.fuse_right _ _ _ _ _ _ q45 q11 (Int.ofNat 4) (Int.ofNat 4) rfl
      have q1003 := Oom.fuse_right _ _ _ _ _ _ q1002 q13 (Int.negSucc 9999) (Int.negSucc 9999) rfl
      have q1004 := Oom.fuse_right _ _ _ _ _ _ q1003 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q1005 := Oom.fuse_cancel _ _ _ _ _ _ q1004 q182 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q1006 := Oom.fuse_both _ _ _ _ _ _ q1005 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
      have q1007 := Oom.fuse_pos _ _ _ _ _ _ q458 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q92
      have q1008 := Oom.fuse_pos _ _ _ _ _ _ q454 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1007 q134
      have q1009 := Oom.fuse_pos _ _ _ _ _ _ q463 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1008 q312
      have q1010 := Oom.fuse_pos _ _ _ _ _ _ q449 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1009 q390
      have q1011 := Oom.fuse_pos _ _ _ _ _ _ q445 rfl rfl rfl false _ q1010 q405
      have q1012 := Oom.fuse_pos _ _ _ _ _ _ q1006 rfl rfl rfl false _ q1011 q975
      have q1013 := Oom.FM.Forward.constImp (Oom.Miss false q1000) _ q1012
      have q1014 := Oom.FM.Forward.lift3 _ _ _ _ q781 q977 q1001 q1013
      have q1015 := Oom.fuse_cancel _ _ _ _ _ _ q764 q177 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q1016 := Oom.fuse_both _ _ _ _ _ _ q1015 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q1017 := Oom.fuse_pos _ _ _ _ _ _ q1016 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1014)
      have q1018 := Oom.fuse_neg _ _ _ _ _ _ q776 rfl rfl rfl false false q1017
      have q1019 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q769 q1018)
      have q1020 := Oom.fuse_pos _ _ _ _ _ _ q766 rfl rfl rfl true _ Oom.miss_zero q1019
      have q1021 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ shield 400 :)) _ (shield_eq 400) (@Eq.refl Bool true)
      have q1022 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 400)
      have q1023 := Oom.fuse_right _ _ _ _ _ _ q1022 q11 (Int.negSucc 399) (Int.ofNat 1) rfl
      have q1024 := Oom.fuse_left _ _ _ _ _ _ q1023 q415 (Int.negSucc 399) (Int.negSucc 0) rfl
      have q1025 := Oom.fuse_cancel _ _ _ _ _ _ q1024 q745 (Int.ofNat 1) (Int.ofNat 1) rfl
      have q1026 := Oom.fuse_both _ _ _ _ _ _ q1025 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
      have q1027 := Oom.fuse_neg _ _ _ _ _ _ q1026 rfl rfl rfl false false q436
      have q1028 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q745 (Oom.dot (Int.negSucc 399) q415 Oom.dotZ)))) _ q1021 q1027
      have q1029 := Oom.fuse_pos _ _ _ _ _ _ q760 rfl rfl rfl true _ q1020 (Oom.FM.Forward.toHolds _ _ q1028)
      have q1030 := Oom.fuse_neg _ _ _ _ _ _ q753 rfl rfl rfl false false q1029
      have q1031 := Oom.fuse_right _ _ _ _ _ _ q1003 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q1032 := Oom.fuse_right _ _ _ _ _ _ q1031 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q1033 := Oom.fuse_cancel _ _ _ _ _ _ q1032 q155 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q1034 := Oom.fuse_both _ _ _ _ _ _ q1033 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q1035 := Oom.fuse_pos _ _ _ _ _ _ q497 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q92
      have q1036 := Oom.fuse_pos _ _ _ _ _ _ q493 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1035 q134
      have q1037 := Oom.fuse_pos _ _ _ _ _ _ q488 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1036 q312
      have q1038 := Oom.fuse_pos _ _ _ _ _ _ q483 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1037 q390
      have q1039 := Oom.fuse_pos _ _ _ _ _ _ q504 rfl rfl rfl false _ q1038 q405
      have q1040 := Oom.fuse_pos _ _ _ _ _ _ q1034 rfl rfl rfl false _ q1039 q1019
      let q1041 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q741 (Oom.dot (Int.negSucc 0) q17 (Oom.dot (Int.negSucc 0) q15 (Oom.dot (Int.negSucc 9999) q13 (Oom.dot (Int.negSucc 395) q11 Oom.dotZ)))))
      have q1042 := Oom.FM.Forward.constImp (Oom.Miss false q1041) _ q1040
      have q1043 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 400) (Int.ofNat 1)
      have q1044 := Oom.fuse_right _ _ _ _ _ _ q1043 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 399999999999999999999999999999999999999) rfl
      have q1045 := Oom.fuse_cancel _ _ _ _ _ _ q1044 q11 (Int.negSucc 399) (Int.ofNat 1) rfl
      have q1046 := Oom.fuse_both _ _ _ _ _ _ q1045 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
      have q1047 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 400000000000000000000000000000000000000) (Int.ofNat 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
      have q1048 := Oom.fuse_cancel _ _ _ _ _ _ q1047 (Oom.V c.R) (Int.negSucc 399999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q1049 := @Eq.refl ℤ (Int.negSucc 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
      have q1050 := Oom.fuse_both _ _ _ _ _ _ q1048 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q1049
      have q1051 := Oom.fuse_pos _ _ _ _ _ _ q1050 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q92
      have q1052 := Oom.fuse_pos _ _ _ _ _ _ q1046 rfl rfl rfl false _ q1051 q134
      have q1053 := Oom.fuse_right _ _ _ _ _ _ q45 q11 (Int.negSucc 399) (Int.negSucc 399) rfl
      have q1054 := Oom.fuse_cancel _ _ _ _ _ _ q1053 q745 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q1055 := Oom.fuse_both _ _ _ _ _ _ q1054 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
      have q1056 := Oom.fuse_pos _ _ _ _ _ _ q1055 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1052 (Oom.FM.Forward.toHolds _ _ q1028)
      have q1057 := Oom.FM.Forward.constImp (Oom.Miss false q1041) _ q1056
      have q1058 := Oom.FM.Forward.lift3 _ _ _ _ q749 q1030 q1042 q1057
      have q1059 := Oom.fuse_cancel _ _ _ _ _ _ q737 q741 (Int.negSucc 0) (Int.ofNat 1) rfl
      have q1060 := Oom.fuse_both _ _ _ _ _ _ q1059 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q1061 := Oom.fuse_pos _ _ _ _ _ _ q1060 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1058)
      have q1062 := Oom.fuse_left _ _ _ _ _ _ q730 q741 (Int.negSucc 0) (Int.negSucc 0) rfl
      have q1063 := Oom.fuse_cancel _ _ _ _ _ _ q1062 (Oom.L (graphExp c)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
      have q1064 := Oom.fuse_both _ _ _ _ _ _ q1063 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
      have q1065 := Oom.fuse_neg _ _ _ _ _ _ q1064 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1061
      have q1066 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q743 q1065)
      have q1067 := Oom.fuse_pos _ _ _ _ _ _ q739 rfl rfl rfl true _ Oom.miss_zero q1066
      have q1074 : (∀ (q6 : Signed q1 × Signed (fastExp c)), Int.natAbs (q6.1.val + q6.2.val) ≤ graphExp c) := fun (q6 : Signed q1 × Signed (fastExp c)) => let q8 := (Int.natAbs q6.1.val + Int.natAbs q6.2.val :); have q9 := (And.left
        (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8)) :); let q19 := (Oom.L (Int.natAbs q6.1.val) :); have q20 := (Oom.fuse_left _ _ _ _ _ _ q18 q19 (Int.ofNat 1) (Int.ofNat 1) rfl :); let q21 := (Oom.L q8 :);
        have q22 := (Oom.fuse_cancel _ _ _ _ _ _ q20 q21 (Int.negSucc 0) (Int.negSucc 0) rfl :); have q23 := (Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) rfl :);
        have q30 := (Oom.fuse_cancel _ _ _ _ _ _ q29 q19 (Int.ofNat 1) (Int.negSucc 0) rfl :); have q31 := (Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl :);
        have q142 := (Oom.fuse_cancel _ _ _ _ _ _ q141 q19 (Int.negSucc 0) (Int.negSucc 0) rfl :); have q143 := (Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl :);
        have q589 := (Oom.fuse_neg _ _ _ _ _ _ q143 rfl rfl rfl false false q588 :); have q590 := (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1)
        (Oom.L q1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Signed.bound q1 q6.1)) q589 :); have q591 := (Oom.fuse_pos _ _ _ _ _ _ q31 rfl rfl rfl true _ q135 (Oom.FM.Forward.toHolds _ _ q590) :);
        have q592 := (Oom.fuse_neg _ _ _ _ _ _ q23 rfl rfl rfl false false q591 :); let q597 := (Oom.L (Int.natAbs q6.2.val) :); have q598 := (Oom.fuse_cancel _ _ _ _ _ _ q596 q597 (Int.ofNat 1) (Int.negSucc 0) rfl :);
        have q599 := (Oom.fuse_both _ _ _ _ _ _ q598 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl :); have q600 := (Oom.Laws.L_leRow _ _ (@Signed.bound (fastExp c) q6.2) :); have q699 := (Oom.fuse_cancel _ _ _ _ _ _ q698 q597
        (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0)) :); have q700 := (Oom.fuse_both _ _ _ _ _ _ q699 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0)) :);
        have q701 := (Oom.fuse_neg _ _ _ _ _ _ q700 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q697 :); have q702 := (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
        (Int.negSucc 0) q597 (Oom.dot (Int.ofNat 1) (Oom.L (fastExp c)) Oom.dotZ)))) _ q600 q701 :); have q703 := (Oom.fuse_pos _ _ _ _ _ _ q599 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q702) :);
        have q704 := (Oom.fuse_left _ _ _ _ _ _ q18 q597 (Int.ofNat 1) (Int.ofNat 1) rfl :); have q705 := (Oom.fuse_cancel _ _ _ _ _ _ q704 q21 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0)) :);
        have q706 := (Oom.fuse_both _ _ _ _ _ _ q705 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0)) :); have q707 := (Oom.fuse_neg _ _ _ _ _ _ q706 (@Eq.refl Bool true) (@Eq.refl Bool true)
        (@Eq.refl Bool true) false false q703 :); have q712 := (Oom.fuse_cancel _ _ _ _ _ _ q711 q21 (Int.negSucc 0) (Int.ofNat 1) rfl :); have q713 := (Oom.fuse_both _ _ _ _ _ _ q712 Oom.dotU (Int.ofNat 1) (Int.ofNat 0)
        (Int.ofNat 1) rfl :); have q732 := (Oom.fuse_cancel _ _ _ _ _ _ q731 q21 (Int.ofNat 1) (Int.ofNat 1) rfl :); have q733 := (Oom.fuse_both _ _ _ _ _ _ q732 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl :);
        have q1068 := (Oom.fuse_neg _ _ _ _ _ _ q733 rfl rfl rfl true true q1067 :); have q1072 := (fun (q7 : Nat.lt (graphExp c) q8) => have q726 := (fun (q724 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q21
        (Oom.dot (Int.negSucc 0) (Oom.L (graphExp c)) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q7) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q21 _ _ rfl) q724) :); have q1069 := (Oom.FM.Forward.toHolds _ _
        (Oom.FM.Forward.lift1 _ _ q726 q1068) :); have q1070 := (Oom.fuse_pos _ _ _ _ _ _ q713 rfl rfl rfl false _ q723 q1069 :); (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q21 (Oom.dot
        (Int.ofNat 1) q19 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q21 (Oom.dot (Int.ofNat 1) q597 Oom.dotZ)))) _ q9 q592 q707 q1070 :) :);
        (LE.le.trans (Int.natAbs_add_le q6.1.val q6.2.val) (Nat.le_of_not_gt q1072) :)
      have q1075 := @Signed.build _ _ _ _ _ q2 (@Cost.addInt _ _ _ _ _ _ q2 q4 q5) q1074
      exact @Cost.le (Signed q1 × Signed (fastExp c)) (OfNat.ofNat (nat_lit 0) + shield (OfNat.ofNat (nat_lit 65536)) * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) q1) + (OfNat.ofNat (nat_lit 0) + shield (OfNat.ofNat
        (nat_lit 65536)) * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) (fastExp c))) + OfNat.ofNat (nat_lit 1024) * ((OfNat.ofNat (nat_lit 1) + zspan fun (s : Signed q1 × Signed (fastExp c)) => s.1.val) + zspan fun
        (s : Signed q1 × Signed (fastExp c)) => s.2.val) + shield (OfNat.ofNat (nat_lit 65536)) * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) (graphExp c))) (c.E / c.H) (GraphIndex c) _ (Deck.own (Signed q1 × Signed
        (fastExp c))) (fun p => addIndex c p.1 p.2) q1075 q0)); 
                   (set_option backward.isDefEq.respectTransparency false in
                    let q2 := Nat.clog 2 (shellExp c)
                    let q3 := shield 65536 * (1 + q2)
                    let q4 := 0 + q3
                    let q5 := Nat.clog 2 (fastExp c)
                    let q6 := shield 65536 * (1 + q5)
                    let q7 := 0 + q6
                    let q8 := q4 + q7
                    let q9 := zspan fun (s : Signed (shellExp c) × Signed (fastExp c)) => s.1.val
                    let q10 := zspan fun (s : Signed (shellExp c) × Signed (fastExp c)) => s.2.val
                    let q11 := 1 + q9 + q10
                    let q12 := 1024 * q11
                    let q13 := q8 + q12
                    let q14 := Nat.clog 2 (graphExp c)
                    let q15 := shield 65536 * (1 + q14)
                    let q16 := q13 + q15
                    have q17 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q16))
                    let q18 := Oom.L q16
                    have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                    let q20 := Oom.V c.dp
                    have q21 := Oom.fuse_right _ _ _ _ _ _ q19 q20 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                    let q22 := Oom.L q13
                    have q23 := Oom.fuse_left _ _ _ _ _ _ q21 q22 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q18 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 1) (Int.ofNat 23) (Int.negSucc 21) rfl
                    have q26 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                    have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 q20 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                    have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.negSucc 21) (Int.ofNat 22) (Int.ofNat 0) rfl
                    have q30 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q13))
                    have q31 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
                    have q32 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
                    let q34 := Oom.L q3
                    let q35 := Oom.L (1 + q2)
                    have q38 := fun (q33 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q34 (Oom.dot (Int.ofNat 1) q35 (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) Oom.dotZ))))) (q36 : Oom.Miss false (Oom.dot
                      (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q34 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ q3 rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q34 _ _ _ (@Oom.Order.step _ _ _ q35 _ _ rfl) rfl) q33) q36
                    have q39 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q40 := Oom.fuse_left _ _ _ _ _ _ q39 q35 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q34 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 20) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                    have q43 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.negSucc 15) (Int.ofNat 16) (Int.ofNat 0) rfl
                    have q45 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ)) (Oom.Laws.L_num_up _ _ (shield_eq 65536) 16 rfl)
                    have q46 := Oom.fuse_pos _ _ _ _ _ _ q44 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q45
                    have q47 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + q2)))
                    have q48 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                    let q49 := Oom.V c.S
                    have q50 := Oom.fuse_right _ _ _ _ _ _ q48 q49 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                    have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 q20 (Int.negSucc 9999) (Int.ofNat 1) rfl
                    have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q53 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
                    have q54 := Oom.fuse_right _ _ _ _ _ _ q53 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999) rfl
                    have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 q49 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
                    have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q57 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000) (Int.ofNat 1)
                    have q58 := Oom.fuse_right _ _ _ _ _ _ q57 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) rfl
                    have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.V c.dS) (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q61 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                    have q62 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                    have q63 := Oom.fuse_right _ _ _ _ _ _ q61 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q62
                    have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 (Oom.V c.R) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q68 := fun (q66 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (M_lower c)
                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q66)
                    have q69 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                    have q70 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q69)
                    have q71 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                    have q73 := Oom.fuse_pos _ _ _ _ _ _ q72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q70
                    have q74 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                    have q77 := Oom.fuse_neg _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q73
                    have q78 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q68 q77)
                    have q79 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                      (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003)
                    have q80 := Oom.fuse_cancel _ _ _ _ _ _ q79 (Oom.V c.M) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q81 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002)
                    have q82 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q81
                    have q83 := Oom.fuse_pos _ _ _ _ _ _ q82 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q78
                    let q85 := Oom.V (shield 1000000000000000000 * c.R0)
                    have q87 := fun (q84 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q85 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R_lower c) (@Oom.Order.restore _ _ _ _
                      (@Oom.Order.step _ _ q85 _ _ _ rfl) q84)
                    have q88 := Oom.fuse_right _ _ _ _ _ _ q19 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                    have q89 := Oom.fuse_left _ _ _ _ _ _ q88 q85 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q90 := Oom.fuse_cancel _ _ _ _ _ _ q89 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q92 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                    have q93 := Oom.fuse_right _ _ _ _ _ _ q92 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                    have q94 := Oom.fuse_left _ _ _ _ _ _ q93 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                    have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 q85 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q99 := fun (q97 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.M)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (R0_lower c)
                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q97)
                    have q100 := Oom.fuse_right _ _ _ _ _ _ q19 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                    have q101 := Oom.fuse_left _ _ _ _ _ _ q100 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q102 := Oom.fuse_cancel _ _ _ _ _ _ q101 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q104 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V c.M) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                    have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q107 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.M)) (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))
                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                    have q108 := Oom.fuse_pos _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q107
                    have q109 := Oom.fuse_neg _ _ _ _ _ _ q103 rfl rfl rfl false false q108
                    have q110 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q99 q109)
                    have q111 := Oom.fuse_cancel _ _ _ _ _ _ q104 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q112 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q113 := Oom.fuse_pos _ _ _ _ _ _ q112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q110
                    have q114 := Oom.fuse_neg _ _ _ _ _ _ q96 rfl rfl rfl false false q113
                    have q115 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q85 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q114
                    have q116 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V c.M) (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                    have q117 := Oom.fuse_cancel _ _ _ _ _ _ q116 q85 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q119 := Oom.fuse_pos _ _ _ _ _ _ q118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q115)
                    have q120 := Oom.fuse_neg _ _ _ _ _ _ q91 rfl rfl rfl false false q119
                    have q121 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q87 q120)
                    have q122 := Oom.fuse_pos _ _ _ _ _ _ q65 rfl rfl rfl true _ q83 q121
                    have q125 := fun (q123 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.R)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                      (dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q123)
                    have q126 := Oom.fuse_right _ _ _ _ _ _ q19 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                    have q127 := Oom.fuse_left _ _ _ _ _ _ q126 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q128 := Oom.fuse_cancel _ _ _ _ _ _ q127 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q130 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V c.R) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                    have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q133 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R)) (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))
                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                    have q134 := Oom.fuse_pos _ _ _ _ _ _ q132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q133
                    have q135 := Oom.fuse_neg _ _ _ _ _ _ q129 rfl rfl rfl false false q134
                    have q136 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q125 q135)
                    have q137 := Oom.fuse_pos _ _ _ _ _ _ q60 rfl rfl rfl true _ q122 q136
                    have q140 := fun (q138 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q49 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dS)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (S_lower c)
                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q49 _ _ rfl) q138)
                    have q141 := Oom.fuse_right _ _ _ _ _ _ q19 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                    have q142 := Oom.fuse_left _ _ _ _ _ _ q141 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q143 := Oom.fuse_cancel _ _ _ _ _ _ q142 q49 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q145 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V c.dS) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                    have q146 := Oom.fuse_cancel _ _ _ _ _ _ q145 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q148 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dS)) (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))
                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                    have q149 := Oom.fuse_pos _ _ _ _ _ _ q147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q148
                    have q150 := Oom.fuse_neg _ _ _ _ _ _ q144 rfl rfl rfl false false q149
                    have q151 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q140 q150)
                    have q152 := Oom.fuse_pos _ _ _ _ _ _ q56 rfl rfl rfl true _ q137 q151
                    have q155 := fun (q153 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q20 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (dp_lower c)
                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q20 _ _ rfl) q153)
                    have q156 := Oom.fuse_right _ _ _ _ _ _ q19 q49 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                    have q157 := Oom.fuse_left _ _ _ _ _ _ q156 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 q20 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q160 := Oom.fuse_cancel _ _ _ _ _ _ q26 q49 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                    have q161 := Oom.fuse_cancel _ _ _ _ _ _ q160 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q162 := Oom.fuse_both _ _ _ _ _ _ q161 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q163 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q49 Oom.dotZ)))
                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                    have q164 := Oom.fuse_pos _ _ _ _ _ _ q162 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q163
                    have q165 := Oom.fuse_neg _ _ _ _ _ _ q159 rfl rfl rfl false false q164
                    have q166 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q155 q165)
                    have q167 := Oom.fuse_pos _ _ _ _ _ _ q52 rfl rfl rfl true _ q152 q166
                    have q168 := Oom.fuse_left _ _ _ _ _ _ q26 q20 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                    have q169 := Oom.fuse_cancel _ _ _ _ _ _ q168 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
                    have q171 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                    have q172 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q171
                    have q173 := Oom.fuse_pos _ _ _ _ _ _ q170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q167 q172
                    have q174 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q175 := Oom.fuse_cancel _ _ _ _ _ _ q174 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q176 := Oom.fuse_both _ _ _ _ _ _ q175 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q177 := Oom.fuse_neg _ _ _ _ _ _ q176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q173
                    let q178 := Nat.clog 2 (c.r ^ 3)
                    let q179 := Nat.clog 2 c.E
                    have q180 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q178 + q179))
                    have q181 := Oom.fuse_right _ _ _ _ _ _ q26 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q182 := Oom.fuse_left _ _ _ _ _ _ q181 q20 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                    have q183 := Oom.fuse_cancel _ _ _ _ _ _ q182 (Oom.L c.R) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q184 := Oom.fuse_both _ _ _ _ _ _ q183 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q185 := Oom.fuse_left _ _ _ _ _ _ q48 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q186 := Oom.fuse_right _ _ _ _ _ _ q185 q49 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                    have q187 := Oom.fuse_cancel _ _ _ _ _ _ q186 q20 (Int.negSucc 9999) (Int.ofNat 1) rfl
                    have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q189 := Oom.fuse_left _ _ _ _ _ _ q53 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q190 := Oom.fuse_right _ _ _ _ _ _ q189 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999) rfl
                    have q191 := Oom.fuse_cancel _ _ _ _ _ _ q190 q49 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
                    have q192 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q193 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000) (Int.ofNat 9999999999999999999999999999999999999999999999999999999999)
                    have q194 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999999999999999999999998)
                    have q195 := Oom.fuse_both _ _ _ _ _ _ q193 (Oom.V c.R) (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q194
                    have q196 := Oom.fuse_cancel _ _ _ _ _ _ q195 (Oom.V c.dS) (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q197 := Oom.fuse_both _ _ _ _ _ _ q196 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q198 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000)
                    have q199 := Oom.fuse_right _ _ _ _ _ _ q198 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                    have q200 := Oom.fuse_cancel _ _ _ _ _ _ q199 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q201 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q202 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
                    have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                    have q205 := Oom.fuse_pos _ _ _ _ _ _ q204 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q78
                    have q206 := Oom.fuse_pos _ _ _ _ _ _ q201 rfl rfl rfl true _ q205 q121
                    have q207 := Oom.fuse_pos _ _ _ _ _ _ q197 rfl rfl rfl true _ q206 q136
                    have q208 := Oom.fuse_pos _ _ _ _ _ _ q192 rfl rfl rfl true _ q207 q151
                    have q209 := Oom.fuse_pos _ _ _ _ _ _ q188 rfl rfl rfl true _ q208 q166
                    have q210 := Oom.fuse_right _ _ _ _ _ _ q19 (Oom.V c.R) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q211 := Oom.fuse_left _ _ _ _ _ _ q210 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q212 := Oom.fuse_cancel _ _ _ _ _ _ q211 (Oom.L c.R) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q213 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q214 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q215 := Oom.fuse_cancel _ _ _ _ _ _ q214 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q217 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R :))
                    have q218 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) (Oom.dot (Int.ofNat 1) (Oom.V c.R) Oom.dotZ)) :) q217
                    have q219 := Oom.fuse_pos _ _ _ _ _ _ q216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q218
                    have q220 := Oom.fuse_neg _ _ _ _ _ _ q213 rfl rfl rfl false false q219
                    have q221 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.R) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (R_upper c)) q220
                    have q222 := Oom.fuse_pos _ _ _ _ _ _ q184 rfl rfl rfl true _ q209 (Oom.FM.Forward.toHolds _ _ q221)
                    have q223 := Oom.fuse_right _ _ _ _ _ _ q19 (Oom.L c.R) (Int.ofNat 1) (Int.negSucc 0) rfl
                    let q224 := Oom.L (Nat.clog 2 c.r * 3)
                    have q225 := Oom.fuse_left _ _ _ _ _ _ q223 q224 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q226 := Oom.fuse_cancel _ _ _ _ _ _ q225 (Oom.L q178) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                    have q230 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 c.r * 3))
                    have q232 := fun (q228 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q224 (Oom.dot (Int.ofNat 1) (Oom.L 3) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.r)) Oom.dotZ))))) (q229 : Oom.Miss false
                      (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q224 Oom.dotZ))) => And.left q230 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q224 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q228) q229
                    have q233 := Oom.fuse_left _ _ _ _ _ _ q223 (Oom.L (Nat.clog 2 c.r)) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q234 := Oom.fuse_left _ _ _ _ _ _ q233 (Oom.L 3) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q235 := Oom.fuse_cancel _ _ _ _ _ _ q234 q224 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q236 := Oom.fuse_both _ _ _ _ _ _ q235 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                    have q237 := Oom.fuse_left _ _ _ _ _ _ q26 (Oom.L c.R) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q238 := Oom.fuse_left _ _ _ _ _ _ q237 (Oom.L (Nat.clog 2 c.r)) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q239 := Oom.fuse_cancel _ _ _ _ _ _ q238 (Oom.L 3) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q241 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (r_eq c)))
                    have q242 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.R))
                    have q243 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 ^ c.R))) (Oom.dot (Int.ofNat 1) (Oom.L c.R) Oom.dotZ)) :) q242
                    have q244 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 (Oom.L (Nat.clog 2 (2 ^ c.R)) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q247 := Oom.fuse_pos _ _ _ _ _ _ q246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q243
                    have q248 := Oom.fuse_left _ _ _ _ _ _ q223 (Oom.L (Nat.clog 2 (2 ^ c.R)) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q249 := Oom.fuse_cancel _ _ _ _ _ _ q248 (Oom.L (Nat.clog 2 c.r)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q250 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q251 := Oom.fuse_neg _ _ _ _ _ _ q250 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q247
                    have q252 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.r)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (2 ^ c.R))) Oom.dotZ))) :) _ q241 q251
                    have q253 := Oom.fuse_cancel _ _ _ _ _ _ q244 (Oom.L (Nat.clog 2 c.r)) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q255 := Oom.fuse_pos _ _ _ _ _ _ q254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q252)
                    have q256 := Oom.fuse_pos _ _ _ _ _ _ q240 rfl rfl rfl true _ q255 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 3 rfl 2 (@Eq.refl Bool true)))
                    have q257 := Oom.fuse_neg _ _ _ _ _ _ q236 rfl rfl rfl false false q256
                    have q258 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 180)
                    let q259 := Oom.L c.M
                    have q260 := Oom.fuse_cancel _ _ _ _ _ _ q258 q259 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q261 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.negSucc 120) (Int.negSucc 58) (Int.negSucc 0) rfl
                    have q264 := fun (q262 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q259 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (M_lower c)
                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q259 _ _ rfl) q262)
                    have q265 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q266 := Oom.fuse_cancel _ _ _ _ _ _ q265 q259 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q267 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                    have q268 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q269 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
                    have q270 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
                    have q271 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q270
                    have q272 := Oom.fuse_pos _ _ _ _ _ _ q269 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q271
                    have q273 := Oom.fuse_neg _ _ _ _ _ _ q267 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q272
                    have q274 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q264 q273)
                    have q275 := Oom.fuse_pos _ _ _ _ _ _ q261 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q274
                    let q277 := Oom.L (shield 1000000000000000000 * c.R0)
                    have q279 := fun (q276 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.R) (Oom.dot (Int.negSucc 0) q277 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (R_lower c) (@Oom.Order.restore _ _ _ _
                      (@Oom.Order.step _ _ q277 _ _ _ rfl) q276)
                    have q280 := Oom.fuse_right _ _ _ _ _ _ q19 q259 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q281 := Oom.fuse_left _ _ _ _ _ _ q280 q277 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q282 := Oom.fuse_cancel _ _ _ _ _ _ q281 (Oom.L c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.ofNat 0) (Int.negSucc 117) (Int.ofNat 118) (@Eq.refl ℤ (Int.ofNat 118))
                    have q288 := fun (q284 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q277 (Oom.dot (Int.negSucc 0) (Oom.L c.R0) (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))))
                      (q285 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (q286 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                      (Oom.L c.R0) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q277 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q284) q285 q286
                    have q289 := Oom.fuse_right _ _ _ _ _ _ q265 q259 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q290 := Oom.fuse_left _ _ _ _ _ _ q289 (Oom.L c.R0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q291 := Oom.fuse_cancel _ _ _ _ _ _ q290 q277 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.ofNat 0) (Int.negSucc 117) (Int.ofNat 118) (@Eq.refl ℤ (Int.ofNat 118))
                    have q293 := Oom.fuse_left _ _ _ _ _ _ q26 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q294 := Oom.fuse_cancel _ _ _ _ _ _ q293 q259 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q295 := Oom.fuse_cancel _ _ _ _ _ _ q294 (Oom.L c.R0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.ofNat 118) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                    let q298 := Oom.L (shield 1000000000000000000 * c.M)
                    have q300 := fun (q297 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.R0) (Oom.dot (Int.negSucc 0) q298 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (R0_lower c) (@Oom.Order.restore _ _ _ _
                      (@Oom.Order.step _ _ q298 _ _ _ rfl) q297)
                    let q304 := Oom.dot (Int.negSucc 0) q259 Oom.dotZ
                    have q306 := fun (q301 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q298 (Oom.dot (Int.negSucc 0) q259 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))))
                      (q302 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (q303 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q304)) =>
                      Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q298 _ _ _ (@Oom.Order.step _ _ _ q259 _ _ rfl) rfl) q301) q302 q303
                    have q307 := Oom.fuse_cancel _ _ _ _ _ _ q265 q259 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q308 := Oom.fuse_cancel _ _ _ _ _ _ q307 q298 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q309 := Oom.fuse_both _ _ _ _ _ _ q308 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                    have q310 := Oom.fuse_neg _ _ _ _ _ _ q309 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q272
                    have q311 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
                    have q312 := Oom.fuse_cancel _ _ _ _ _ _ q311 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
                    have q314 := Oom.fuse_pos _ _ _ _ _ _ q313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q271
                    let q315 := Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) q298 q304)
                    have q316 := Oom.FM.Forward.constImp (Oom.Miss false q315) _ q314
                    have q317 := Oom.fuse_cancel _ _ _ _ _ _ q311 q259 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
                    have q319 := Oom.fuse_pos _ _ _ _ _ _ q318 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q274
                    have q320 := Oom.FM.Forward.constImp (Oom.Miss false q315) _ q319
                    have q321 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q306 q310 q316 q320)
                    have q322 := Oom.fuse_cancel _ _ _ _ _ _ q26 q259 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 q298 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
                    have q325 := Oom.fuse_pos _ _ _ _ _ _ q324 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q321
                    have q326 := Oom.fuse_left _ _ _ _ _ _ q280 q298 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 (Oom.L c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                    have q329 := Oom.fuse_neg _ _ _ _ _ _ q328 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q325
                    have q330 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q300 q329)
                    have q331 := Oom.fuse_pos _ _ _ _ _ _ q296 rfl rfl rfl true _ q272 q330
                    have q332 := Oom.fuse_neg _ _ _ _ _ _ q292 rfl rfl rfl false false q331
                    have q333 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 119)
                    have q334 := Oom.fuse_cancel _ _ _ _ _ _ q333 q259 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q335 := Oom.fuse_both _ _ _ _ _ _ q334 Oom.dotU (Int.negSucc 59) (Int.negSucc 58) (Int.negSucc 0) rfl
                    have q336 := Oom.fuse_pos _ _ _ _ _ _ q335 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q274
                    have q337 := Oom.fuse_right _ _ _ _ _ _ q26 q259 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q338 := Oom.fuse_cancel _ _ _ _ _ _ q337 (Oom.L c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q339 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
                    have q340 := Oom.fuse_pos _ _ _ _ _ _ q339 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q336 q330
                    have q341 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 117) Oom.dotU (Oom.dot (Int.ofNat 1) q277 q304))) _ q340
                    have q342 := Oom.FM.Forward.lift3 _ _ _ _ q288 q332 (@Oom.FM.Forward.constImp _ _ q314) q341
                    have q343 := Oom.fuse_cancel _ _ _ _ _ _ q322 q277 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q344 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.ofNat 118) (Int.negSucc 117) (Int.ofNat 0) rfl
                    have q345 := Oom.fuse_pos _ _ _ _ _ _ q344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q342)
                    have q346 := Oom.fuse_neg _ _ _ _ _ _ q283 rfl rfl rfl false false q345
                    have q347 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q279 q346)
                    have q348 := Oom.fuse_cancel _ _ _ _ _ _ q337 (Oom.L c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q349 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.negSucc 2) (Int.negSucc 117) (Int.negSucc 120) rfl
                    have q350 := Oom.fuse_pos _ _ _ _ _ _ q349 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q275 q347
                    have q351 := Oom.fuse_cancel _ _ _ _ _ _ q223 q224 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q352 := Oom.fuse_both _ _ _ _ _ _ q351 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) rfl
                    have q353 := Oom.fuse_neg _ _ _ _ _ _ q352 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q350
                    have q354 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q232 q257 q353)
                    have q355 := Oom.fuse_cancel _ _ _ _ _ _ q244 q224 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q356 := Oom.fuse_both _ _ _ _ _ _ q355 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                    have q357 := Oom.fuse_pos _ _ _ _ _ _ q356 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q354
                    have q358 := Oom.fuse_neg _ _ _ _ _ _ q227 rfl rfl rfl false false q357
                    have q359 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q178) (Oom.dot (Int.ofNat 1) q224 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.C.pow c.r 3)) q358
                    have q360 := Oom.fuse_right _ _ _ _ _ _ q168 (Oom.L c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q361 := Oom.fuse_cancel _ _ _ _ _ _ q360 (Oom.L q178) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q362 := Oom.fuse_both _ _ _ _ _ _ q361 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q363 := Oom.fuse_pos _ _ _ _ _ _ q362 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q222 (Oom.FM.Forward.toHolds _ _ q359)
                    let q364 := Oom.L (q178 + q179)
                    have q365 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L q178) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q366 := Oom.fuse_cancel _ _ _ _ _ _ q365 q364 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                    have q368 := Oom.fuse_neg _ _ _ _ _ _ q367 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q363
                    have q369 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (E_eq c)))
                    have q370 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 c.T + Nat.clog 2 c.P))
                    have q371 := Oom.fuse_right _ _ _ _ _ _ q26 (Oom.V c.dS) (Int.ofNat 4) (Int.ofNat 4) rfl
                    have q372 := Oom.fuse_left _ _ _ _ _ _ q371 q20 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                    have q373 := Oom.fuse_cancel _ _ _ _ _ _ q372 (Oom.L (Nat.clog 2 c.T)) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q374 := Oom.fuse_both _ _ _ _ _ _ q373 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q375 := Oom.fuse_left _ _ _ _ _ _ q48 (Oom.V c.dS) (Int.ofNat 4) (Int.ofNat 4) rfl
                    have q376 := Oom.fuse_right _ _ _ _ _ _ q375 q49 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                    have q377 := Oom.fuse_cancel _ _ _ _ _ _ q376 q20 (Int.negSucc 9999) (Int.ofNat 1) rfl
                    have q378 := Oom.fuse_both _ _ _ _ _ _ q377 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q379 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999996) (Int.ofNat 1)
                    have q380 := Oom.fuse_right _ _ _ _ _ _ q379 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999995999999999999999999) rfl
                    have q381 := Oom.fuse_cancel _ _ _ _ _ _ q380 (Oom.V c.dS) (Int.negSucc 9999999999999999999999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q383 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999996000000000000000000) (Int.ofNat 1)
                    have q384 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999995999999999999999999999999999999999999999999999999999999)
                    have q385 := Oom.fuse_right _ _ _ _ _ _ q383 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999)
                      (Int.negSucc 9999999999999999999999999999999999999995999999999999999999999999999999999999999999999999999999) q384
                    have q386 := Oom.fuse_cancel _ _ _ _ _ _ q385 (Oom.V c.R) (Int.negSucc 9999999999999999999999999999999999999995999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q388 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000)
                      (Int.ofNat 9999999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000001)
                    have q389 := Oom.fuse_cancel _ _ _ _ _ _ q388 (Oom.V c.M) (Int.negSucc 9999999999999999999999999999999999999995999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q390 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                    have q391 := Oom.fuse_both _ _ _ _ _ _ q389 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q390
                    have q392 := Oom.fuse_pos _ _ _ _ _ _ q391 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q78
                    have q393 := Oom.fuse_pos _ _ _ _ _ _ q387 rfl rfl rfl true _ q392 q121
                    have q394 := Oom.fuse_pos _ _ _ _ _ _ q382 rfl rfl rfl true _ q393 q136
                    have q395 := Oom.fuse_both _ _ _ _ _ _ q53 (Oom.V c.dS) (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999995) rfl
                    have q396 := Oom.fuse_cancel _ _ _ _ _ _ q395 q49 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
                    have q397 := Oom.fuse_both _ _ _ _ _ _ q396 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q398 := Oom.fuse_pos _ _ _ _ _ _ q397 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q394 q151
                    have q399 := Oom.fuse_pos _ _ _ _ _ _ q378 rfl rfl rfl true _ q398 q166
                    have q400 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (T_eq c)))
                    have q401 := Oom.fuse_right _ _ _ _ _ _ q19 (Oom.V c.dS) (Int.ofNat 4) (Int.negSucc 3) rfl
                    have q402 := Oom.fuse_left _ _ _ _ _ _ q401 (Oom.L (Nat.clog 2 (2 ^ c.dT)) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q403 := Oom.fuse_cancel _ _ _ _ _ _ q402 (Oom.L (Nat.clog 2 c.T)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q404 := Oom.fuse_both _ _ _ _ _ _ q403 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q405 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dT))
                    have q406 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.S ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                    have q407 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                    have q408 := Oom.fuse_right _ _ _ _ _ _ q407 (Oom.V c.dS) (Int.ofNat 4) (Int.negSucc 0) rfl
                    have q409 := Oom.fuse_left _ _ _ _ _ _ q408 (Oom.L c.S) (Int.ofNat 4) (Int.ofNat 1) rfl
                    let q410 := Oom.L (c.S ^ 4)
                    have q411 := Oom.fuse_cancel _ _ _ _ _ _ q409 q410 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q412 := Oom.fuse_both _ _ _ _ _ _ q411 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q413 := Oom.fuse_right _ _ _ _ _ _ q19 (Oom.V c.dS) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q414 := Oom.fuse_left _ _ _ _ _ _ q413 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q415 := Oom.fuse_cancel _ _ _ _ _ _ q414 (Oom.L c.S) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q417 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q418 := Oom.fuse_cancel _ _ _ _ _ _ q417 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q419 := Oom.fuse_both _ _ _ _ _ _ q418 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q420 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS :))
                    have q421 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dS)) (Oom.dot (Int.ofNat 1) (Oom.V c.dS) Oom.dotZ)) :) q420
                    have q422 := Oom.fuse_pos _ _ _ _ _ _ q419 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q421
                    have q423 := Oom.fuse_neg _ _ _ _ _ _ q416 rfl rfl rfl false false q422
                    have q424 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.S) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dS)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                      (S_eq c))) q423
                    have q425 := Oom.fuse_cancel _ _ _ _ _ _ q417 (Oom.L c.S) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q426 := Oom.fuse_both _ _ _ _ _ _ q425 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q427 := Oom.fuse_pos _ _ _ _ _ _ q426 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q424)
                    have q428 := Oom.fuse_neg _ _ _ _ _ _ q412 rfl rfl rfl false false q427
                    have q429 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
                    have q430 := Oom.fuse_right _ _ _ _ _ _ q429 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 3999999999999999999) rfl
                    have q431 := Oom.fuse_cancel _ _ _ _ _ _ q430 (Oom.V c.dS) (Int.negSucc 3) (Int.ofNat 1) rfl
                    have q432 := Oom.fuse_both _ _ _ _ _ _ q431 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q433 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000) (Int.ofNat 1)
                    have q434 := Oom.fuse_right _ _ _ _ _ _ q433 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) rfl
                    have q435 := Oom.fuse_cancel _ _ _ _ _ _ q434 (Oom.V c.R) (Int.negSucc 3999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q436 := Oom.fuse_both _ _ _ _ _ _ q435 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q437 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000001)
                    have q438 := Oom.fuse_cancel _ _ _ _ _ _ q437 (Oom.V c.M) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q439 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000)
                    have q440 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q439
                    have q441 := Oom.fuse_pos _ _ _ _ _ _ q440 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q78
                    have q442 := Oom.fuse_pos _ _ _ _ _ _ q436 rfl rfl rfl true _ q441 q121
                    have q443 := Oom.fuse_pos _ _ _ _ _ _ q432 rfl rfl rfl true _ q442 q136
                    have q444 := Oom.fuse_cancel _ _ _ _ _ _ q401 q410 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q445 := Oom.fuse_both _ _ _ _ _ _ q444 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                    have q446 := Oom.fuse_neg _ _ _ _ _ _ q445 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q443
                    have q447 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q410 (Oom.dot (Int.ofNat 4) (Oom.L c.S) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                      (Int.negSucc 0) q410 Oom.dotZ))) _ q406 q428 q446
                    have q448 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V c.dS) (Int.negSucc 3) (Int.ofNat 4) rfl
                    have q449 := Oom.fuse_cancel _ _ _ _ _ _ q448 q410 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q450 := Oom.fuse_both _ _ _ _ _ _ q449 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q451 := Oom.fuse_pos _ _ _ _ _ _ q450 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q447)
                    have q452 := Oom.fuse_left _ _ _ _ _ _ q401 q410 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q453 := Oom.fuse_cancel _ _ _ _ _ _ q452 (Oom.L c.dT) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q454 := Oom.fuse_both _ _ _ _ _ _ q453 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q455 := Oom.fuse_neg _ _ _ _ _ _ q454 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q451
                    have q456 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dT) (Oom.dot (Int.ofNat 1) q410 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (dT_eq c))) q455
                    have q457 := Oom.fuse_cancel _ _ _ _ _ _ q448 (Oom.L c.dT) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q458 := Oom.fuse_both _ _ _ _ _ _ q457 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q459 := Oom.fuse_pos _ _ _ _ _ _ q458 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q456)
                    have q460 := Oom.fuse_left _ _ _ _ _ _ q401 (Oom.L c.dT) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q461 := Oom.fuse_cancel _ _ _ _ _ _ q460 (Oom.L (Nat.clog 2 (2 ^ c.dT)) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q462 := Oom.fuse_both _ _ _ _ _ _ q461 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q463 := Oom.fuse_neg _ _ _ _ _ _ q462 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q459
                    have q464 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 ^ c.dT))) (Oom.dot (Int.ofNat 1) (Oom.L c.dT) Oom.dotZ))) :) _ q405 q463
                    have q465 := Oom.fuse_cancel _ _ _ _ _ _ q448 (Oom.L (Nat.clog 2 (2 ^ c.dT)) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q467 := Oom.fuse_pos _ _ _ _ _ _ q466 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q464)
                    have q468 := Oom.fuse_neg _ _ _ _ _ _ q404 rfl rfl rfl false false q467
                    have q469 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.T)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (2 ^ c.dT))) Oom.dotZ))) :) _ q400 q468
                    have q470 := Oom.fuse_pos _ _ _ _ _ _ q374 rfl rfl rfl true _ q399 (Oom.FM.Forward.toHolds _ _ q469)
                    have q471 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L (Nat.clog 2 c.T)) (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q472 := Oom.L (Nat.clog 2 c.T + Nat.clog 2 c.P)
                    have q473 := Oom.fuse_cancel _ _ _ _ _ _ q471 q472 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q474 := Oom.fuse_both _ _ _ _ _ _ q473 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q475 := Oom.fuse_neg _ _ _ _ _ _ q474 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q470
                    have q476 := Oom.Laws.L_leRow _ _ (@Oom.Push.cLog _ _ (@Oom.eq_le _ _ (@P_eq c)))
                    let q477 := Nat.clog 2 (2 ^ c.h)
                    have q478 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q477 + Nat.clog 2 c.h))
                    have q479 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.h))
                    have q480 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                    have q481 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                    have q482 := Oom.fuse_right _ _ _ _ _ _ q481 q20 (Int.ofNat 10000) (Int.negSucc 0) rfl
                    have q483 := Oom.fuse_left _ _ _ _ _ _ q482 (Oom.L c.p) (Int.ofNat 10000) (Int.ofNat 1) rfl
                    let q484 := Oom.L (c.p ^ shield 10000)
                    have q485 := Oom.fuse_cancel _ _ _ _ _ _ q483 q484 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q486 := Oom.fuse_both _ _ _ _ _ _ q485 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q487 := Oom.fuse_right _ _ _ _ _ _ q19 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q488 := Oom.fuse_left _ _ _ _ _ _ q487 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q489 := Oom.fuse_cancel _ _ _ _ _ _ q488 (Oom.L c.p) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q490 := Oom.fuse_both _ _ _ _ _ _ q489 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q491 := Oom.fuse_cancel _ _ _ _ _ _ q26 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q492 := Oom.fuse_cancel _ _ _ _ _ _ q491 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q493 := Oom.fuse_both _ _ _ _ _ _ q492 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q494 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                    have q495 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q20 Oom.dotZ)) :) q494
                    have q496 := Oom.fuse_pos _ _ _ _ _ _ q493 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q495
                    have q497 := Oom.fuse_neg _ _ _ _ _ _ q490 rfl rfl rfl false false q496
                    have q498 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.p) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                      (p_eq c))) q497
                    have q499 := Oom.fuse_cancel _ _ _ _ _ _ q491 (Oom.L c.p) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q500 := Oom.fuse_both _ _ _ _ _ _ q499 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q501 := Oom.fuse_pos _ _ _ _ _ _ q500 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q498)
                    have q502 := Oom.fuse_neg _ _ _ _ _ _ q486 rfl rfl rfl false false q501
                    have q503 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                      (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                    have q504 := Oom.fuse_cancel _ _ _ _ _ _ q503 (Oom.V c.M) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q505 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                    have q506 := Oom.fuse_both _ _ _ _ _ _ q504 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q505
                    have q507 := Oom.fuse_pos _ _ _ _ _ _ q506 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q78
                    have q508 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                    have q509 := Oom.fuse_pos _ _ _ _ _ _ q508 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q507 q121
                    have q510 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                    have q511 := Oom.fuse_pos _ _ _ _ _ _ q510 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q509 q136
                    have q512 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                    have q513 := Oom.fuse_pos _ _ _ _ _ _ q512 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q511 q151
                    have q514 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                    have q515 := Oom.fuse_pos _ _ _ _ _ _ q514 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q513 q166
                    have q516 := Oom.fuse_cancel _ _ _ _ _ _ q21 q484 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q517 := Oom.fuse_both _ _ _ _ _ _ q516 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                    have q518 := Oom.fuse_neg _ _ _ _ _ _ q517 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q515
                    let q519 := Oom.dot (Int.negSucc 0) q484 Oom.dotZ
                    have q520 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q484 (Oom.dot (Int.ofNat 10000) (Oom.L c.p) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                      (Int.negSucc 0) Oom.dotU q519)) _ q480 q502 q518
                    have q521 := Oom.fuse_cancel _ _ _ _ _ _ q27 q484 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q522 := Oom.fuse_both _ _ _ _ _ _ q521 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q523 := Oom.fuse_pos _ _ _ _ _ _ q522 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q520)
                    have q524 := Oom.fuse_left _ _ _ _ _ _ q21 q484 (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q525 := Oom.L c.h
                    have q526 := Oom.fuse_cancel _ _ _ _ _ _ q524 q525 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q527 := Oom.fuse_both _ _ _ _ _ _ q526 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q528 := Oom.fuse_neg _ _ _ _ _ _ q527 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q523
                    have q529 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q525 (Oom.dot (Int.ofNat 1) q484 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (h_eq c))) q528
                    have q530 := Oom.fuse_cancel _ _ _ _ _ _ q27 q525 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q531 := Oom.fuse_both _ _ _ _ _ _ q530 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q532 := Oom.fuse_pos _ _ _ _ _ _ q531 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q529)
                    have q533 := Oom.fuse_left _ _ _ _ _ _ q21 q525 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q534 := Oom.fuse_cancel _ _ _ _ _ _ q533 (Oom.L q477) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q535 := Oom.fuse_both _ _ _ _ _ _ q534 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q536 := Oom.fuse_neg _ _ _ _ _ _ q535 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q532
                    have q537 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q477) (Oom.dot (Int.ofNat 1) q525 Oom.dotZ)))) _ q479 q536
                    have q538 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.L q477) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q539 := Oom.fuse_both _ _ _ _ _ _ q538 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q540 := Oom.fuse_pos _ _ _ _ _ _ q539 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q537)
                    let q541 := Oom.L (q477 + Nat.clog 2 c.h)
                    have q542 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L q477) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q543 := Oom.fuse_cancel _ _ _ _ _ _ q542 q541 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q544 := Oom.fuse_both _ _ _ _ _ _ q543 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q545 := Oom.fuse_neg _ _ _ _ _ _ q544 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q540
                    let q546 := Oom.L (Nat.clog 2 c.h)
                    have q547 := Oom.fuse_right _ _ _ _ _ _ q26 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q548 := Oom.fuse_left _ _ _ _ _ _ q547 q20 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                    have q549 := Oom.fuse_right _ _ _ _ _ _ q548 q259 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q550 := Oom.fuse_cancel _ _ _ _ _ _ q549 q546 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q551 := Oom.fuse_both _ _ _ _ _ _ q550 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.ofNat 14) rfl
                    have q552 := Oom.fuse_right _ _ _ _ _ _ q26 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q553 := Oom.fuse_left _ _ _ _ _ _ q552 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q554 := Oom.fuse_left _ _ _ _ _ _ q553 q20 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                    have q555 := Oom.fuse_cancel _ _ _ _ _ _ q554 q259 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q556 := Oom.fuse_both _ _ _ _ _ _ q555 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                    have q557 := Oom.fuse_left _ _ _ _ _ _ q48 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q558 := Oom.fuse_left _ _ _ _ _ _ q557 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q559 := Oom.fuse_right _ _ _ _ _ _ q558 q49 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                    have q560 := Oom.fuse_cancel _ _ _ _ _ _ q559 q20 (Int.negSucc 9999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q561 := Oom.fuse_both _ _ _ _ _ _ q560 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                    have q562 := Oom.fuse_left _ _ _ _ _ _ q53 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q563 := Oom.fuse_both _ _ _ _ _ _ q562 (Oom.V c.dS) (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999998) rfl
                    have q564 := Oom.fuse_cancel _ _ _ _ _ _ q563 q49 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
                    have q565 := Oom.fuse_both _ _ _ _ _ _ q564 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
                    have q566 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999999) (Int.ofNat 1)
                    have q567 := Oom.fuse_left _ _ _ _ _ _ q566 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q568 := Oom.fuse_right _ _ _ _ _ _ q567 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999998999999999999999999) rfl
                    have q569 := Oom.fuse_cancel _ _ _ _ _ _ q568 (Oom.V c.dS) (Int.negSucc 9999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q570 := Oom.fuse_both _ _ _ _ _ _ q569 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                    have q571 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999999000000000000000000) (Int.ofNat 1)
                    have q572 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998)
                    have q573 := Oom.fuse_both _ _ _ _ _ _ q571 (Oom.V c.M) (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999)
                      (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998) q572
                    have q574 := Oom.fuse_cancel _ _ _ _ _ _ q573 (Oom.V c.R) (Int.negSucc 9999999999999999999999999999999999999998999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q575 := Oom.fuse_both _ _ _ _ _ _ q574 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
                    have q576 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999)
                      (Int.ofNat 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998999999999999999986)
                    have q577 := Oom.fuse_cancel _ _ _ _ _ _ q576 (Oom.V c.M) (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q578 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998999999999999999985)
                    have q579 := Oom.fuse_both _ _ _ _ _ _ q577 Oom.dotU (Int.ofNat 14) (Int.negSucc 999999999999999999) (Int.negSucc 0) q578
                    have q580 := Oom.fuse_pos _ _ _ _ _ _ q579 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q78
                    have q581 := Oom.fuse_pos _ _ _ _ _ _ q575 rfl rfl rfl true _ q580 q121
                    have q582 := Oom.fuse_pos _ _ _ _ _ _ q570 rfl rfl rfl true _ q581 q136
                    have q583 := Oom.fuse_pos _ _ _ _ _ _ q565 rfl rfl rfl true _ q582 q151
                    have q584 := Oom.fuse_pos _ _ _ _ _ _ q561 rfl rfl rfl true _ q583 q166
                    have q585 := Oom.fuse_right _ _ _ _ _ _ q19 (Oom.V c.M) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q586 := Oom.fuse_left _ _ _ _ _ _ q585 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q587 := Oom.fuse_cancel _ _ _ _ _ _ q586 q259 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q588 := Oom.fuse_both _ _ _ _ _ _ q587 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q589 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q590 := Oom.fuse_cancel _ _ _ _ _ _ q589 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q591 := Oom.fuse_both _ _ _ _ _ _ q590 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q592 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M :))
                    have q593 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.M)) (Oom.dot (Int.ofNat 1) (Oom.V c.M) Oom.dotZ)) :) q592
                    have q594 := Oom.fuse_pos _ _ _ _ _ _ q591 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q593
                    have q595 := Oom.fuse_neg _ _ _ _ _ _ q588 rfl rfl rfl false false q594
                    have q596 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q259 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.M)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (M_upper c)) q595
                    have q597 := Oom.fuse_pos _ _ _ _ _ _ q556 rfl rfl rfl true _ q584 (Oom.FM.Forward.toHolds _ _ q596)
                    have q598 := Oom.fuse_right _ _ _ _ _ _ q413 q259 (Int.ofNat 1) (Int.negSucc 0) rfl
                    let q599 := Oom.L (Nat.clog 2 (c.p ^ shield 10000))
                    have q600 := Oom.fuse_left _ _ _ _ _ _ q598 q599 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q601 := Oom.fuse_cancel _ _ _ _ _ _ q600 q546 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q602 := Oom.fuse_both _ _ _ _ _ _ q601 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
                    let q604 := Oom.L (Nat.clog 2 c.p * shield 10000)
                    let q605 := Oom.L (Nat.clog 2 c.p)
                    have q608 := fun (q603 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q604 (Oom.dot (Int.ofNat 1) (Oom.L (shield 10000)) (Oom.dot (Int.ofNat 1) q605 Oom.dotZ))))) (q606 : Oom.Miss false
                      (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q604 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q604 _ _ _
                      (@Oom.Order.step _ _ q605 _ _ _ rfl) rfl) q603) q606
                    have q609 := Oom.fuse_left _ _ _ _ _ _ q598 q605 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q610 := Oom.fuse_left _ _ _ _ _ _ q609 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                    have q611 := Oom.fuse_cancel _ _ _ _ _ _ q610 q604 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q612 := Oom.fuse_both _ _ _ _ _ _ q611 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
                    have q613 := Oom.fuse_left _ _ _ _ _ _ q26 (Oom.V c.dS) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q614 := Oom.fuse_left _ _ _ _ _ _ q613 q259 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q615 := Oom.fuse_left _ _ _ _ _ _ q614 q605 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q616 := Oom.fuse_cancel _ _ _ _ _ _ q615 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q617 := Oom.fuse_both _ _ _ _ _ _ q616 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) rfl
                    have q618 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (p_eq c)))
                    have q619 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dp))
                    let q621 := Oom.L (c.M * c.S)
                    have q623 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.M * c.S))
                    have q625 := fun (q620 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q621 (Oom.dot (Int.ofNat 1) (Oom.L c.S) (Oom.dot (Int.ofNat 1) q259 Oom.dotZ))))) (q622 : Oom.Miss false (Oom.dot
                      (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q621 Oom.dotZ))) => And.left q623 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q621 _ _ _ (@Oom.Order.step _ _ q259 _ _ _ rfl) rfl) q620) q622
                    have q626 := Oom.fuse_cancel _ _ _ _ _ _ q413 q259 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q627 := Oom.fuse_left _ _ _ _ _ _ q626 (Oom.L c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q628 := Oom.fuse_cancel _ _ _ _ _ _ q627 q621 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q629 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q630 := Oom.fuse_neg _ _ _ _ _ _ q629 rfl rfl rfl false false q427
                    have q631 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
                    have q632 := Oom.fuse_right _ _ _ _ _ _ q631 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 49999999999999999) rfl
                    have q633 := Oom.fuse_cancel _ _ _ _ _ _ q632 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q634 := Oom.fuse_both _ _ _ _ _ _ q633 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 59))
                    have q635 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000) (Int.ofNat 1)
                    have q636 := Oom.fuse_right _ _ _ _ _ _ q635 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 49999999999999999999999999999999999999999999999999999) rfl
                    have q637 := Oom.fuse_cancel _ _ _ _ _ _ q636 (Oom.V c.R) (Int.negSucc 49999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q638 := Oom.fuse_both _ _ _ _ _ _ q637 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q639 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000) (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000003)
                    have q640 := Oom.fuse_cancel _ _ _ _ _ _ q639 (Oom.V c.M) (Int.negSucc 49999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q641 := @Eq.refl ℤ (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000002)
                    have q642 := Oom.fuse_both _ _ _ _ _ _ q640 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q641
                    have q643 := Oom.fuse_pos _ _ _ _ _ _ q642 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q78
                    have q644 := Oom.fuse_pos _ _ _ _ _ _ q638 rfl rfl rfl true _ q643 q121
                    have q645 := Oom.fuse_pos _ _ _ _ _ _ q634 rfl rfl rfl true _ q644 q136
                    have q646 := Oom.fuse_cancel _ _ _ _ _ _ q613 q259 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q647 := Oom.fuse_both _ _ _ _ _ _ q646 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
                    have q648 := Oom.fuse_pos _ _ _ _ _ _ q647 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q645 q274
                    have q649 := Oom.fuse_cancel _ _ _ _ _ _ q598 q621 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q650 := Oom.fuse_both _ _ _ _ _ _ q649 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q651 := Oom.fuse_neg _ _ _ _ _ _ q650 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q648
                    have q652 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q625 q630 q651)
                    have q653 := Oom.fuse_cancel _ _ _ _ _ _ q417 q259 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q654 := Oom.fuse_cancel _ _ _ _ _ _ q653 q621 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q655 := Oom.fuse_both _ _ _ _ _ _ q654 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q656 := Oom.fuse_pos _ _ _ _ _ _ q655 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q652
                    have q657 := Oom.fuse_left _ _ _ _ _ _ q598 q621 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q658 := Oom.fuse_cancel _ _ _ _ _ _ q657 (Oom.L c.dp) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q659 := Oom.fuse_both _ _ _ _ _ _ q658 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q660 := Oom.fuse_neg _ _ _ _ _ _ q659 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q656
                    have q661 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dp) (Oom.dot (Int.ofNat 1) q621 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (dp_eq c))) q660
                    have q662 := Oom.fuse_cancel _ _ _ _ _ _ q653 (Oom.L c.dp) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q663 := Oom.fuse_both _ _ _ _ _ _ q662 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q664 := Oom.fuse_pos _ _ _ _ _ _ q663 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q661)
                    let q665 := Oom.L (Nat.clog 2 (2 ^ c.dp))
                    have q666 := Oom.fuse_left _ _ _ _ _ _ q598 (Oom.L c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q667 := Oom.fuse_cancel _ _ _ _ _ _ q666 q665 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q668 := Oom.fuse_both _ _ _ _ _ _ q667 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q669 := Oom.fuse_neg _ _ _ _ _ _ q668 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q664
                    have q670 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q665 (Oom.dot (Int.ofNat 1) (Oom.L c.dp) Oom.dotZ)))) _ q619 q669
                    have q671 := Oom.fuse_cancel _ _ _ _ _ _ q653 q665 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q672 := Oom.fuse_both _ _ _ _ _ _ q671 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q673 := Oom.fuse_pos _ _ _ _ _ _ q672 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q670)
                    have q674 := Oom.fuse_left _ _ _ _ _ _ q598 q665 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q675 := Oom.fuse_cancel _ _ _ _ _ _ q674 q605 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q676 := Oom.fuse_both _ _ _ _ _ _ q675 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q677 := Oom.fuse_neg _ _ _ _ _ _ q676 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q673
                    have q678 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q605 (Oom.dot (Int.ofNat 1) q665 Oom.dotZ)))) _ q618 q677
                    have q679 := Oom.fuse_cancel _ _ _ _ _ _ q653 q605 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q680 := Oom.fuse_both _ _ _ _ _ _ q679 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q681 := Oom.fuse_pos _ _ _ _ _ _ q680 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q678)
                    have q682 := Oom.fuse_pos _ _ _ _ _ _ q617 rfl rfl rfl true _ q681 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 10000 (shield_eq 10000) 14 (@Eq.refl Bool true)))
                    have q683 := Oom.fuse_neg _ _ _ _ _ _ q612 rfl rfl rfl false false q682
                    have q684 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                    have q685 := Oom.fuse_right _ _ _ _ _ _ q684 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 499999999999999999) rfl
                    have q686 := Oom.fuse_cancel _ _ _ _ _ _ q685 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q687 := Oom.fuse_both _ _ _ _ _ _ q686 Oom.dotU (Int.negSucc 73) (Int.ofNat 0) (Int.negSucc 36) (@Eq.refl ℤ (Int.negSucc 73))
                    have q688 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000) (Int.ofNat 1)
                    have q689 := Oom.fuse_right _ _ _ _ _ _ q688 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 499999999999999999999999999999999999999999999999999999) rfl
                    have q690 := Oom.fuse_cancel _ _ _ _ _ _ q689 (Oom.V c.R) (Int.negSucc 499999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q691 := Oom.fuse_both _ _ _ _ _ _ q690 Oom.dotU (Int.negSucc 36) (Int.ofNat 0) (Int.negSucc 36) (@Eq.refl ℤ (Int.negSucc 36))
                    have q692 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000000000000) (Int.ofNat 500000000000000000000000000000000000000000000000000000000000000000000037)
                    have q693 := Oom.fuse_cancel _ _ _ _ _ _ q692 (Oom.V c.M) (Int.negSucc 499999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q694 := @Eq.refl ℤ (Int.negSucc 500000000000000000000000000000000000000000000000000000000000000000000036)
                    have q695 := Oom.fuse_both _ _ _ _ _ _ q693 Oom.dotU (Int.negSucc 36) (Int.negSucc 999999999999999999) (Int.negSucc 0) q694
                    have q696 := Oom.fuse_pos _ _ _ _ _ _ q695 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q78
                    have q697 := Oom.fuse_pos _ _ _ _ _ _ q691 rfl rfl rfl true _ q696 q121
                    have q698 := Oom.fuse_pos _ _ _ _ _ _ q687 rfl rfl rfl true _ q697 q136
                    have q699 := Oom.fuse_both _ _ _ _ _ _ q646 Oom.dotU (Int.negSucc 14) (Int.negSucc 58) (Int.negSucc 73) rfl
                    have q700 := Oom.fuse_pos _ _ _ _ _ _ q699 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q698 q274
                    have q701 := Oom.fuse_cancel _ _ _ _ _ _ q598 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q702 := Oom.fuse_both _ _ _ _ _ _ q701 Oom.dotU (Int.negSucc 0) (Int.ofNat 14) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
                    have q703 := Oom.fuse_neg _ _ _ _ _ _ q702 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q700
                    have q704 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q608 q683 q703)
                    have q705 := Oom.fuse_cancel _ _ _ _ _ _ q653 q604 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q706 := Oom.fuse_both _ _ _ _ _ _ q705 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q707 := Oom.fuse_pos _ _ _ _ _ _ q706 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q704
                    have q708 := Oom.fuse_left _ _ _ _ _ _ q598 q604 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q709 := Oom.fuse_cancel _ _ _ _ _ _ q708 q599 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q710 := Oom.fuse_both _ _ _ _ _ _ q709 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
                    have q711 := Oom.fuse_neg _ _ _ _ _ _ q710 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q707
                    have q712 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q599 (Oom.dot (Int.ofNat 1) q604 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.pow _ _)) q711
                    have q713 := Oom.fuse_cancel _ _ _ _ _ _ q653 q599 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q714 := Oom.fuse_both _ _ _ _ _ _ q713 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q715 := Oom.fuse_pos _ _ _ _ _ _ q714 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q712)
                    have q716 := Oom.fuse_neg _ _ _ _ _ _ q602 rfl rfl rfl false false q715
                    have q717 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q546 (Oom.dot (Int.ofNat 1) q599 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.Push.cLog _ _ (Oom.eq_le _ _
                      (h_eq c)))) q716
                    have q718 := Oom.fuse_pos _ _ _ _ _ _ q551 rfl rfl rfl true _ q597 (Oom.FM.Forward.toHolds _ _ q717)
                    have q719 := Oom.fuse_left _ _ _ _ _ _ q21 q546 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q720 := Oom.fuse_cancel _ _ _ _ _ _ q719 q541 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q721 := Oom.fuse_both _ _ _ _ _ _ q720 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q722 := Oom.fuse_neg _ _ _ _ _ _ q721 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q718
                    have q723 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q541 (Oom.dot (Int.ofNat 1) (Oom.L q477) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                      (Int.negSucc 0) q541 (Oom.dot (Int.ofNat 1) q546 Oom.dotZ)))) _ (And.left q478) q545 q722
                    have q724 := Oom.fuse_cancel _ _ _ _ _ _ q27 q541 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q725 := Oom.fuse_both _ _ _ _ _ _ q724 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                    have q726 := Oom.fuse_pos _ _ _ _ _ _ q725 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q723)
                    have q727 := Oom.fuse_left _ _ _ _ _ _ q21 q541 (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q728 := 2 ^ c.h * c.h
                    let q729 := Oom.L (Nat.clog 2 q728)
                    have q730 := Oom.fuse_cancel _ _ _ _ _ _ q727 q729 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q731 := Oom.fuse_both _ _ _ _ _ _ q730 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q732 := Oom.fuse_neg _ _ _ _ _ _ q731 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q726
                    have q733 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q729 (Oom.dot (Int.ofNat 1) q541 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ _)) q732
                    have q734 := Oom.fuse_cancel _ _ _ _ _ _ q27 q729 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q735 := Oom.fuse_both _ _ _ _ _ _ q734 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                    have q736 := Oom.fuse_pos _ _ _ _ _ _ q735 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q733)
                    have q737 := Oom.fuse_left _ _ _ _ _ _ q21 q729 (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q738 := q728 / c.s ^ 4
                    let q739 := Oom.L (Nat.clog 2 q738)
                    have q740 := Oom.fuse_cancel _ _ _ _ _ _ q737 q739 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q741 := Oom.fuse_both _ _ _ _ _ _ q740 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q742 := Oom.fuse_neg _ _ _ _ _ _ q741 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q736
                    have q743 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q739 (Oom.dot (Int.ofNat 1) q729 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.div _ _)) q742
                    have q744 := Oom.fuse_cancel _ _ _ _ _ _ q27 q739 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q745 := Oom.fuse_both _ _ _ _ _ _ q744 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                    have q746 := Oom.fuse_pos _ _ _ _ _ _ q745 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q743)
                    have q747 := Oom.fuse_left _ _ _ _ _ _ q21 q739 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q748 := Oom.fuse_cancel _ _ _ _ _ _ q747 (Oom.L (Nat.clog 2 c.P)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q749 := Oom.fuse_both _ _ _ _ _ _ q748 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q750 := Oom.fuse_neg _ _ _ _ _ _ q749 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q746
                    have q751 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.P)) (Oom.dot (Int.ofNat 1) q739 Oom.dotZ)))) _ q476 q750
                    have q752 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.L (Nat.clog 2 c.P)) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q753 := Oom.fuse_both _ _ _ _ _ _ q752 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                    have q754 := Oom.fuse_pos _ _ _ _ _ _ q753 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q751)
                    have q755 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L (Nat.clog 2 c.P)) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q756 := Oom.fuse_cancel _ _ _ _ _ _ q755 q472 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q757 := Oom.fuse_both _ _ _ _ _ _ q756 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q758 := Oom.fuse_neg _ _ _ _ _ _ q757 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q754
                    have q759 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q472 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.T)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                      (Oom.dot (Int.negSucc 0) q472 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.P)) Oom.dotZ)))) _ (And.left q370) q475 q758
                    have q760 := Oom.fuse_cancel _ _ _ _ _ _ q27 q472 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q761 := Oom.fuse_both _ _ _ _ _ _ q760 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                    have q762 := Oom.fuse_pos _ _ _ _ _ _ q761 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q759)
                    have q763 := Oom.fuse_left _ _ _ _ _ _ q21 q472 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q764 := Oom.fuse_cancel _ _ _ _ _ _ q763 (Oom.L (Nat.clog 2 (c.T * c.P))) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q765 := Oom.fuse_both _ _ _ _ _ _ q764 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                    have q766 := Oom.fuse_neg _ _ _ _ _ _ q765 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q762
                    have q767 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (c.T * c.P))) (Oom.dot (Int.ofNat 1) q472 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                      (@Oom.C.mul _ _)) q766
                    have q768 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.L (Nat.clog 2 (c.T * c.P))) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q769 := Oom.fuse_both _ _ _ _ _ _ q768 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q770 := Oom.fuse_pos _ _ _ _ _ _ q769 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q767)
                    have q771 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L (Nat.clog 2 (c.T * c.P))) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q772 := Oom.fuse_cancel _ _ _ _ _ _ q771 (Oom.L q179) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q773 := Oom.fuse_both _ _ _ _ _ _ q772 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                    have q774 := Oom.fuse_neg _ _ _ _ _ _ q773 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q770
                    have q775 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q179) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (c.T * c.P))) Oom.dotZ)))) _ q369 q774
                    have q776 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.L q179) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q777 := Oom.fuse_both _ _ _ _ _ _ q776 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                    have q778 := Oom.fuse_pos _ _ _ _ _ _ q777 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q775)
                    have q779 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L q179) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q780 := Oom.fuse_cancel _ _ _ _ _ _ q779 q364 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q781 := Oom.fuse_both _ _ _ _ _ _ q780 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                    have q782 := Oom.fuse_neg _ _ _ _ _ _ q781 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q778
                    let q783 := Oom.dot (Int.ofNat 1) (Oom.L q179) Oom.dotZ
                    have q784 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q364 (Oom.dot (Int.ofNat 1) (Oom.L q178) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                      (Int.negSucc 0) q364 q783))) _ (And.left q180) q368 q782
                    have q785 := Oom.fuse_cancel _ _ _ _ _ _ q27 q364 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q786 := Oom.fuse_both _ _ _ _ _ _ q785 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                    have q787 := Oom.fuse_pos _ _ _ _ _ _ q786 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q784)
                    have q788 := Oom.fuse_left _ _ _ _ _ _ q21 q364 (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q789 := Oom.L (Nat.clog 2 (c.r ^ 3 * c.E))
                    have q790 := Oom.fuse_cancel _ _ _ _ _ _ q788 q789 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q791 := Oom.fuse_both _ _ _ _ _ _ q790 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q792 := Oom.fuse_neg _ _ _ _ _ _ q791 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q787
                    have q793 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q789 (Oom.dot (Int.ofNat 1) q364 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ _)) q792
                    have q794 := Oom.fuse_cancel _ _ _ _ _ _ q27 q789 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q795 := Oom.fuse_both _ _ _ _ _ _ q794 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                    have q796 := Oom.fuse_pos _ _ _ _ _ _ q795 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q793)
                    have q797 := Oom.fuse_left _ _ _ _ _ _ q21 q789 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q798 := Oom.fuse_cancel _ _ _ _ _ _ q797 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q799 := Oom.fuse_both _ _ _ _ _ _ q798 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q800 := Oom.fuse_neg _ _ _ _ _ _ q799 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q796
                    have q801 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) (Oom.dot (Int.ofNat 1) q789 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q2 _ (@Oom.Push.cLog _ _
                      (@Oom.eq_le _ _ rfl))) q800
                    have q802 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.L q2) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q803 := Oom.fuse_both _ _ _ _ _ _ q802 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                    have q804 := Oom.fuse_pos _ _ _ _ _ _ q803 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q801)
                    have q805 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q806 := Oom.fuse_cancel _ _ _ _ _ _ q805 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q807 := Oom.fuse_both _ _ _ _ _ _ q806 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q808 := Oom.fuse_neg _ _ _ _ _ _ q807 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q804
                    let q809 := Oom.dot (Int.ofNat 1) (Oom.L q2) Oom.dotZ
                    have q810 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q35 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                      (Int.negSucc 0) q35 q809))) _ q47 q177 q808
                    have q811 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q812 := Oom.fuse_cancel _ _ _ _ _ _ q811 q35 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q813 := Oom.fuse_both _ _ _ _ _ _ q812 Oom.dotU (Int.negSucc 19) (Int.ofNat 4) (Int.negSucc 15) (@Eq.refl ℤ (Int.negSucc 15))
                    have q814 := Oom.fuse_pos _ _ _ _ _ _ q813 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q46 (Oom.FM.Forward.toHolds _ _ q810)
                    have q815 := Oom.fuse_neg _ _ _ _ _ _ q42 rfl rfl rfl false false q814
                    have q816 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                      (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021)
                    have q817 := Oom.fuse_cancel _ _ _ _ _ _ q816 (Oom.V c.M) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q818 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020)
                    have q819 := Oom.fuse_both _ _ _ _ _ _ q817 Oom.dotU (Int.negSucc 20) (Int.negSucc 999999999999999999) (Int.negSucc 0) q818
                    have q820 := Oom.fuse_pos _ _ _ _ _ _ q819 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q78
                    have q821 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.negSucc 20) (Int.ofNat 0) (Int.negSucc 20) rfl
                    have q822 := Oom.fuse_pos _ _ _ _ _ _ q821 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q820 q121
                    have q823 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.negSucc 20) (Int.ofNat 0) (Int.negSucc 20) rfl
                    have q824 := Oom.fuse_pos _ _ _ _ _ _ q823 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q822 q136
                    have q825 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.negSucc 20) (Int.ofNat 0) (Int.negSucc 20) rfl
                    have q826 := Oom.fuse_pos _ _ _ _ _ _ q825 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q824 q151
                    have q827 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.negSucc 20) (Int.ofNat 0) (Int.negSucc 20) rfl
                    have q828 := Oom.fuse_pos _ _ _ _ _ _ q827 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q826 q166
                    have q829 := Oom.fuse_cancel _ _ _ _ _ _ q21 q34 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q830 := Oom.fuse_both _ _ _ _ _ _ q829 Oom.dotU (Int.negSucc 0) (Int.ofNat 20) (Int.negSucc 20) rfl
                    have q831 := Oom.fuse_neg _ _ _ _ _ _ q830 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q828
                    have q832 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q38 q815 q831)
                    have q833 := Oom.fuse_cancel _ _ _ _ _ _ q27 q34 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q834 := Oom.fuse_both _ _ _ _ _ _ q833 Oom.dotU (Int.negSucc 19) (Int.ofNat 20) (Int.ofNat 0) rfl
                    have q835 := Oom.fuse_pos _ _ _ _ _ _ q834 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q832
                    have q836 := Oom.fuse_left _ _ _ _ _ _ q21 q34 (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q837 := Oom.L q4
                    have q838 := Oom.fuse_cancel _ _ _ _ _ _ q836 q837 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q839 := Oom.fuse_both _ _ _ _ _ _ q838 Oom.dotU (Int.ofNat 0) (Int.ofNat 20) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                    have q840 := Oom.fuse_neg _ _ _ _ _ _ q839 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q835
                    have q841 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q842 := Oom.fuse_both _ _ _ _ _ _ q841 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q843 := Oom.fuse_pos _ _ _ _ _ _ q842 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                    have q844 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q837 (Oom.dot (Int.ofNat 10000) q20 Oom.dotZ)))) _ q843
                    have q845 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q837 (Oom.dot (Int.ofNat 1) q34 Oom.dotZ)))) _ _ (And.right q32) q840 q844
                    have q846 := Oom.fuse_cancel _ _ _ _ _ _ q27 q837 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q847 := Oom.fuse_both _ _ _ _ _ _ q846 Oom.dotU (Int.negSucc 19) (Int.ofNat 20) (Int.ofNat 0) rfl
                    have q848 := Oom.fuse_pos _ _ _ _ _ _ q847 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q845)
                    have q849 := Oom.fuse_left _ _ _ _ _ _ q21 q837 (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q850 := Oom.L q8
                    have q851 := Oom.fuse_cancel _ _ _ _ _ _ q849 q850 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q852 := Oom.fuse_both _ _ _ _ _ _ q851 Oom.dotU (Int.ofNat 1) (Int.ofNat 21) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                    have q853 := Oom.fuse_neg _ _ _ _ _ _ q852 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q848
                    have q854 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q7))
                    let q856 := Oom.L q6
                    let q857 := Oom.L (1 + q5)
                    have q860 := fun (q855 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q856 (Oom.dot (Int.ofNat 1) q857 (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) Oom.dotZ))))) (q858 : Oom.Miss false
                      (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q856 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ q6 rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q856 _ _ _
                      (@Oom.Order.step _ _ _ q857 _ _ rfl) rfl) q855) q858
                    have q861 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + q5)))
                    let q862 := Nat.clog 2 (c.s ^ shield 300)
                    have q863 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q179 + q862))
                    have q864 := Oom.fuse_left _ _ _ _ _ _ q48 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q865 := Oom.fuse_right _ _ _ _ _ _ q864 q49 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                    have q866 := Oom.fuse_cancel _ _ _ _ _ _ q865 q20 (Int.negSucc 9999) (Int.ofNat 1) rfl
                    have q867 := Oom.fuse_both _ _ _ _ _ _ q866 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                    have q868 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999999000000000000000000000000000000000000000000000000000000)
                      (Int.ofNat 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999999999999999999993)
                    have q869 := Oom.fuse_cancel _ _ _ _ _ _ q868 (Oom.V c.M) (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q870 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999999999999999999992)
                    have q871 := Oom.fuse_both _ _ _ _ _ _ q869 Oom.dotU (Int.ofNat 7) (Int.negSucc 999999999999999999) (Int.negSucc 0) q870
                    have q872 := Oom.fuse_pos _ _ _ _ _ _ q871 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q78
                    have q873 := Oom.fuse_right _ _ _ _ _ _ q571 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999) rfl
                    have q874 := Oom.fuse_cancel _ _ _ _ _ _ q873 (Oom.V c.R) (Int.negSucc 9999999999999999999999999999999999999998999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q875 := Oom.fuse_both _ _ _ _ _ _ q874 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                    have q876 := Oom.fuse_pos _ _ _ _ _ _ q875 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q872 q121
                    have q877 := Oom.fuse_right _ _ _ _ _ _ q566 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999998999999999999999999) rfl
                    have q878 := Oom.fuse_cancel _ _ _ _ _ _ q877 (Oom.V c.dS) (Int.negSucc 9999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q879 := Oom.fuse_both _ _ _ _ _ _ q878 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                    have q880 := Oom.fuse_pos _ _ _ _ _ _ q879 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q876 q136
                    have q881 := Oom.fuse_both _ _ _ _ _ _ q53 (Oom.V c.dS) (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999998) rfl
                    have q882 := Oom.fuse_cancel _ _ _ _ _ _ q881 q49 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
                    have q883 := Oom.fuse_both _ _ _ _ _ _ q882 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                    have q884 := Oom.fuse_pos _ _ _ _ _ _ q883 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q880 q151
                    have q885 := Oom.fuse_pos _ _ _ _ _ _ q867 rfl rfl rfl true _ q884 q166
                    let q887 := Nat.clog 2 c.s
                    let q888 := Oom.L (q887 * shield 300)
                    let q889 := Oom.dot (Int.ofNat 1) (Oom.L q887) Oom.dotZ
                    have q892 := fun (q886 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q888 (Oom.dot (Int.ofNat 1) (Oom.L (shield 300)) q889)))) (q890 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                      (Int.negSucc 0) q888 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q887 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q888 _ _ _ (@Oom.Order.step _ _ _ _ _ q889 rfl) rfl) q886) q890
                    have q893 := Oom.fuse_left _ _ _ _ _ _ q413 (Oom.L q887) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q894 := Oom.fuse_left _ _ _ _ _ _ q893 (Oom.L (shield 300)) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q895 := Oom.fuse_cancel _ _ _ _ _ _ q894 q888 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q896 := Oom.fuse_both _ _ _ _ _ _ q895 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
                    have q897 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (s_eq c)))
                    have q898 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.S))
                    have q899 := Oom.fuse_left _ _ _ _ _ _ q413 (Oom.L c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q900 := 2 ^ c.S
                    have q901 := Oom.fuse_cancel _ _ _ _ _ _ q899 (Oom.L (Nat.clog 2 q900)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q902 := Oom.fuse_both _ _ _ _ _ _ q901 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q903 := Oom.fuse_neg _ _ _ _ _ _ q902 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q427
                    have q904 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q900)) (Oom.dot (Int.ofNat 1) (Oom.L c.S) Oom.dotZ)))) _ q898 q903
                    have q905 := Oom.fuse_cancel _ _ _ _ _ _ q417 (Oom.L (Nat.clog 2 q900)) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q906 := Oom.fuse_both _ _ _ _ _ _ q905 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q907 := Oom.fuse_pos _ _ _ _ _ _ q906 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q904)
                    have q908 := Oom.fuse_left _ _ _ _ _ _ q413 (Oom.L (Nat.clog 2 q900)) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q909 := Oom.fuse_cancel _ _ _ _ _ _ q908 (Oom.L q887) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q910 := Oom.fuse_both _ _ _ _ _ _ q909 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q911 := Oom.fuse_neg _ _ _ _ _ _ q910 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q907
                    have q912 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q887) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q900)) Oom.dotZ)))) _ q897 q911
                    have q913 := Oom.fuse_cancel _ _ _ _ _ _ q417 (Oom.L q887) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q914 := Oom.fuse_both _ _ _ _ _ _ q913 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q915 := Oom.fuse_pos _ _ _ _ _ _ q914 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q912)
                    have q916 := Oom.fuse_left _ _ _ _ _ _ q613 (Oom.L q887) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q917 := Oom.fuse_cancel _ _ _ _ _ _ q916 (Oom.L (shield 300)) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q918 := Oom.fuse_both _ _ _ _ _ _ q917 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q919 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 300)) Oom.dotZ)) (Oom.Laws.L_num_up _ _ (shield_eq 300) 9 rfl)
                    have q920 := Oom.fuse_pos _ _ _ _ _ _ q918 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q915 q919
                    have q921 := Oom.fuse_neg _ _ _ _ _ _ q896 rfl rfl rfl false false q920
                    have q922 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 10)
                    have q923 := Oom.fuse_right _ _ _ _ _ _ q922 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 99999999999999999) rfl
                    have q924 := Oom.fuse_cancel _ _ _ _ _ _ q923 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q925 := Oom.fuse_both _ _ _ _ _ _ q924 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 9))
                    have q926 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000000000000000) (Int.ofNat 1)
                    have q927 := Oom.fuse_right _ _ _ _ _ _ q926 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 99999999999999999999999999999999999999999999999999999) rfl
                    have q928 := Oom.fuse_cancel _ _ _ _ _ _ q927 (Oom.V c.R) (Int.negSucc 99999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q929 := Oom.fuse_both _ _ _ _ _ _ q928 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q930 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000000000000000000000000000000000000000000000000000) (Int.ofNat 100000000000000000000000000000000000000000000000000000000000000000000001)
                    have q931 := Oom.fuse_cancel _ _ _ _ _ _ q930 (Oom.V c.M) (Int.negSucc 99999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q932 := @Eq.refl ℤ (Int.negSucc 100000000000000000000000000000000000000000000000000000000000000000000000)
                    have q933 := Oom.fuse_both _ _ _ _ _ _ q931 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q932
                    have q934 := Oom.fuse_pos _ _ _ _ _ _ q933 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q78
                    have q935 := Oom.fuse_pos _ _ _ _ _ _ q929 rfl rfl rfl true _ q934 q121
                    have q936 := Oom.fuse_pos _ _ _ _ _ _ q925 rfl rfl rfl true _ q935 q136
                    have q937 := Oom.fuse_cancel _ _ _ _ _ _ q413 q888 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q938 := Oom.fuse_both _ _ _ _ _ _ q937 Oom.dotU (Int.negSucc 0) (Int.ofNat 9) (Int.negSucc 9) rfl
                    have q939 := Oom.fuse_neg _ _ _ _ _ _ q938 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q936
                    have q940 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q892 q921 q939)
                    have q941 := Oom.fuse_cancel _ _ _ _ _ _ q417 q888 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q942 := Oom.fuse_both _ _ _ _ _ _ q941 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) rfl
                    have q943 := Oom.fuse_pos _ _ _ _ _ _ q942 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q940
                    have q944 := Oom.fuse_left _ _ _ _ _ _ q413 q888 (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q945 := Oom.L q862
                    have q946 := Oom.fuse_cancel _ _ _ _ _ _ q944 q945 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q947 := Oom.fuse_both _ _ _ _ _ _ q946 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
                    have q948 := Oom.fuse_neg _ _ _ _ _ _ q947 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q943
                    have q949 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q945 (Oom.dot (Int.ofNat 1) q888 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q862 _ (@Oom.C.pow _ _)) q948
                    have q950 := Oom.fuse_cancel _ _ _ _ _ _ q548 q945 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q951 := Oom.fuse_both _ _ _ _ _ _ q950 Oom.dotU (Int.negSucc 1) (Int.ofNat 9) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                    have q952 := Oom.fuse_pos _ _ _ _ _ _ q951 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q885 (Oom.FM.Forward.toHolds _ _ q949)
                    have q953 := Oom.fuse_left _ _ _ _ _ _ q21 q945 (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q954 := Oom.L (q179 + q862)
                    have q955 := Oom.fuse_cancel _ _ _ _ _ _ q953 q954 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q956 := Oom.fuse_both _ _ _ _ _ _ q955 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                    have q957 := Oom.fuse_neg _ _ _ _ _ _ q956 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q952
                    have q958 := Oom.fuse_cancel _ _ _ _ _ _ q779 q954 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q959 := Oom.fuse_both _ _ _ _ _ _ q958 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                    have q960 := Oom.fuse_neg _ _ _ _ _ _ q959 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q778
                    have q961 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q954 q783))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q954 (Oom.dot
                      (Int.ofNat 1) q945 Oom.dotZ)))) _ (And.left q863) q960 q957
                    have q962 := Oom.fuse_cancel _ _ _ _ _ _ q27 q954 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q963 := Oom.fuse_both _ _ _ _ _ _ q962 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                    have q964 := Oom.fuse_pos _ _ _ _ _ _ q963 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q961)
                    have q965 := Oom.fuse_left _ _ _ _ _ _ q21 q954 (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q966 := Oom.L (Nat.clog 2 (c.E * c.s ^ shield 300))
                    have q967 := Oom.fuse_cancel _ _ _ _ _ _ q965 q966 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q968 := Oom.fuse_both _ _ _ _ _ _ q967 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q969 := Oom.fuse_neg _ _ _ _ _ _ q968 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q964
                    have q970 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q966 (Oom.dot (Int.ofNat 1) q954 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ _)) q969
                    have q971 := Oom.fuse_cancel _ _ _ _ _ _ q27 q966 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q972 := Oom.fuse_both _ _ _ _ _ _ q971 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                    have q973 := Oom.fuse_pos _ _ _ _ _ _ q972 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q970)
                    have q974 := Oom.fuse_left _ _ _ _ _ _ q21 q966 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q975 := Oom.fuse_cancel _ _ _ _ _ _ q974 (Oom.L q5) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q976 := Oom.fuse_both _ _ _ _ _ _ q975 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q977 := Oom.fuse_neg _ _ _ _ _ _ q976 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q973
                    have q978 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q5) (Oom.dot (Int.ofNat 1) q966 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q5 _ (@Oom.Push.cLog _ _
                      (@Oom.eq_le _ _ rfl))) q977
                    have q979 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.L q5) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q980 := Oom.fuse_both _ _ _ _ _ _ q979 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                    have q981 := Oom.fuse_pos _ _ _ _ _ _ q980 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q978)
                    have q982 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L q5) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q983 := Oom.fuse_cancel _ _ _ _ _ _ q982 q857 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q984 := Oom.fuse_both _ _ _ _ _ _ q983 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q985 := Oom.fuse_neg _ _ _ _ _ _ q984 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q981
                    let q986 := Oom.dot (Int.ofNat 1) (Oom.L q5) Oom.dotZ
                    have q987 := Oom.fuse_cancel _ _ _ _ _ _ q174 q857 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q988 := Oom.fuse_both _ _ _ _ _ _ q987 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q989 := Oom.fuse_neg _ _ _ _ _ _ q988 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q173
                    have q990 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q857 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                      (Int.negSucc 0) q857 q986))) _ q861 q989 q985
                    have q991 := Oom.fuse_cancel _ _ _ _ _ _ q811 q857 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q992 := Oom.fuse_both _ _ _ _ _ _ q991 Oom.dotU (Int.negSucc 19) (Int.ofNat 4) (Int.negSucc 15) (@Eq.refl ℤ (Int.negSucc 15))
                    have q993 := Oom.fuse_pos _ _ _ _ _ _ q992 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q46 (Oom.FM.Forward.toHolds _ _ q990)
                    have q994 := Oom.fuse_left _ _ _ _ _ _ q39 q857 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q995 := Oom.fuse_cancel _ _ _ _ _ _ q994 q856 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q996 := Oom.fuse_both _ _ _ _ _ _ q995 Oom.dotU (Int.ofNat 0) (Int.ofNat 20) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                    have q997 := Oom.fuse_neg _ _ _ _ _ _ q996 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q993
                    have q998 := Oom.FM.Forward.lift2 _ _ _ q860 q997 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q21 q856 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true)
                      (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q828)
                    have q999 := Oom.fuse_cancel _ _ _ _ _ _ q27 q856 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1000 := Oom.fuse_both _ _ _ _ _ _ q999 Oom.dotU (Int.negSucc 19) (Int.ofNat 20) (Int.ofNat 0) rfl
                    have q1001 := Oom.fuse_pos _ _ _ _ _ _ q1000 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q998)
                    have q1002 := Oom.fuse_left _ _ _ _ _ _ q21 q856 (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q1003 := Oom.L q7
                    have q1004 := Oom.fuse_cancel _ _ _ _ _ _ q1002 q1003 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1005 := Oom.fuse_both _ _ _ _ _ _ q1004 Oom.dotU (Int.ofNat 0) (Int.ofNat 20) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                    have q1006 := Oom.fuse_neg _ _ _ _ _ _ q1005 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1001
                    have q1007 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1003 (Oom.dot (Int.ofNat 1) q856 Oom.dotZ)))) _ _ (And.right q854) q1006 (@Oom.FM.Forward.constImp _ _ q843)
                    have q1008 := Oom.fuse_cancel _ _ _ _ _ _ q27 q1003 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1009 := Oom.fuse_both _ _ _ _ _ _ q1008 Oom.dotU (Int.negSucc 19) (Int.ofNat 20) (Int.ofNat 0) rfl
                    have q1010 := Oom.fuse_pos _ _ _ _ _ _ q1009 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1007)
                    have q1011 := Oom.fuse_left _ _ _ _ _ _ q21 q1003 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1012 := Oom.fuse_cancel _ _ _ _ _ _ q1011 q850 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1013 := Oom.fuse_both _ _ _ _ _ _ q1012 Oom.dotU (Int.ofNat 1) (Int.ofNat 21) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                    have q1014 := Oom.fuse_neg _ _ _ _ _ _ q1013 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1010
                    have q1015 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q850 (Oom.dot (Int.ofNat 1) q837 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                      (Int.negSucc 0) q850 (Oom.dot (Int.ofNat 1) q1003 Oom.dotZ)))) _ q31 q853 q1014
                    have q1016 := Oom.fuse_cancel _ _ _ _ _ _ q27 q850 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1017 := Oom.fuse_both _ _ _ _ _ _ q1016 Oom.dotU (Int.negSucc 20) (Int.ofNat 21) (Int.ofNat 0) rfl
                    have q1018 := Oom.fuse_pos _ _ _ _ _ _ q1017 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1015)
                    have q1019 := Oom.fuse_left _ _ _ _ _ _ q21 q850 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1020 := Oom.fuse_cancel _ _ _ _ _ _ q1019 q22 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1021 := Oom.fuse_both _ _ _ _ _ _ q1020 Oom.dotU (Int.ofNat 1) (Int.ofNat 22) (Int.negSucc 20) (@Eq.refl ℤ (Int.negSucc 20))
                    have q1022 := Oom.fuse_neg _ _ _ _ _ _ q1021 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1018
                    have q1023 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 5)
                    have q1024 := Oom.fuse_cancel _ _ _ _ _ _ q1023 q20 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                    let q1025 := Oom.L q12
                    have q1026 := Oom.fuse_cancel _ _ _ _ _ _ q1024 q1025 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1027 := Oom.fuse_both _ _ _ _ _ _ q1026 Oom.dotU (Int.negSucc 20) (Int.ofNat 16) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 4))
                    let q1029 := Oom.L q11
                    have q1032 := fun (q1028 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1025 (Oom.dot (Int.ofNat 1) q1029 (Oom.dot (Int.ofNat 1) (Oom.L 1024) Oom.dotZ))))) (q1030 : Oom.Miss false (Oom.dot
                      (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1025 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q12)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1025 _ _ _
                      (@Oom.Order.step _ _ _ q1029 _ _ rfl) rfl) q1028) q1030
                    have q1033 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1034 := Oom.fuse_left _ _ _ _ _ _ q1033 q1029 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1035 := Oom.fuse_cancel _ _ _ _ _ _ q1034 q1025 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1036 := Oom.fuse_both _ _ _ _ _ _ q1035 Oom.dotU (Int.ofNat 0) (Int.ofNat 16) (Int.negSucc 15) (@Eq.refl ℤ (Int.negSucc 15))
                    have q1037 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + q9)))
                    have q1038 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
                    have q1039 := Oom.fuse_left _ _ _ _ _ _ q1038 q20 (Int.negSucc 9999) (Int.negSucc 2499) rfl
                    have q1040 := Oom.fuse_cancel _ _ _ _ _ _ q1039 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1041 := Oom.fuse_both _ _ _ _ _ _ q1040 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 0) rfl
                    have q1042 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500) (Int.ofNat 1)
                    have q1043 := Oom.fuse_right _ _ _ _ _ _ q1042 q49 (Int.negSucc 999999999999999999) (Int.negSucc 2499999999999999999999) rfl
                    have q1044 := Oom.fuse_cancel _ _ _ _ _ _ q1043 q20 (Int.negSucc 2499) (Int.ofNat 1) rfl
                    have q1045 := Oom.fuse_both _ _ _ _ _ _ q1044 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1046 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500000000000000000000) (Int.ofNat 1)
                    have q1047 := Oom.fuse_right _ _ _ _ _ _ q1046 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 2499999999999999999999999999999999999999) rfl
                    have q1048 := Oom.fuse_cancel _ _ _ _ _ _ q1047 q49 (Int.negSucc 2499999999999999999999) (Int.ofNat 1) rfl
                    have q1049 := Oom.fuse_both _ _ _ _ _ _ q1048 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1050 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500000000000000000000000000000000000000) (Int.ofNat 1)
                    have q1051 := Oom.fuse_right _ _ _ _ _ _ q1050 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 2499999999999999999999999999999999999999999999999999999999) rfl
                    have q1052 := Oom.fuse_cancel _ _ _ _ _ _ q1051 (Oom.V c.dS) (Int.negSucc 2499999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1053 := Oom.fuse_both _ _ _ _ _ _ q1052 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1054 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                    have q1055 := @Eq.refl ℤ (Int.negSucc 2499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                    have q1056 := Oom.fuse_right _ _ _ _ _ _ q1054 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999)
                      (Int.negSucc 2499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q1055
                    have q1057 := Oom.fuse_cancel _ _ _ _ _ _ q1056 (Oom.V c.R) (Int.negSucc 2499999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1058 := Oom.fuse_both _ _ _ _ _ _ q1057 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1059 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                      (Int.ofNat 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                    have q1060 := Oom.fuse_cancel _ _ _ _ _ _ q1059 (Oom.V c.M) (Int.negSucc 2499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1061 := @Eq.refl ℤ (Int.negSucc 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                    have q1062 := Oom.fuse_both _ _ _ _ _ _ q1060 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1061
                    have q1063 := Oom.fuse_pos _ _ _ _ _ _ q1062 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q78
                    have q1064 := Oom.fuse_pos _ _ _ _ _ _ q1058 rfl rfl rfl true _ q1063 q121
                    have q1065 := Oom.fuse_pos _ _ _ _ _ _ q1053 rfl rfl rfl true _ q1064 q136
                    have q1066 := Oom.fuse_pos _ _ _ _ _ _ q1049 rfl rfl rfl true _ q1065 q151
                    have q1067 := Oom.fuse_pos _ _ _ _ _ _ q1045 rfl rfl rfl true _ q1066 q166
                    have q1068 := Oom.fuse_pos _ _ _ _ _ _ q1041 rfl rfl rfl true _ q1067 q172
                    let q1069 := Oom.L (1 + q9)
                    have q1070 := Oom.fuse_cancel _ _ _ _ _ _ q174 q1069 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1071 := Oom.fuse_both _ _ _ _ _ _ q1070 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                    have q1072 := Oom.fuse_neg _ _ _ _ _ _ q1071 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1068
                    have q1073 := @Eq.refl ℕ (span fun (s : Signed (shellExp c) × Signed (fastExp c)) => Int.natAbs s.1.val)
                    let q1074 := Nat.clog (OfNat.ofNat (nat_lit 2)) (peak fun (s : Signed (shellExp c) × Signed (fastExp c)) => Int.natAbs s.1.val)
                    let q1075 := max q1074 (Nat.clog 2 1)
                    have q1076 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1075 + 1)))
                    have q1079 := fun (q1077 : Signed (shellExp c) × Signed (fastExp c)) => Nat.le_trans (@Signed.bound (shellExp c) q1077.1) (Nat.le_refl (shellExp c))
                    have q1080 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q1079))
                    let q1081 := Oom.L q1074
                    have q1082 := Oom.fuse_cancel _ _ _ _ _ _ q805 q1081 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1083 := Oom.fuse_both _ _ _ _ _ _ q1082 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q1084 := Oom.fuse_neg _ _ _ _ _ _ q1083 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q804
                    have q1085 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1081 q809))) _ q1080 q1084
                    have q1086 := Oom.fuse_cancel _ _ _ _ _ _ q27 q1081 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1087 := Oom.fuse_both _ _ _ _ _ _ q1086 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                    have q1088 := Oom.fuse_pos _ _ _ _ _ _ q1087 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1085)
                    have q1089 := Oom.fuse_left _ _ _ _ _ _ q21 q1081 (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q1090 := Oom.L q1075
                    have q1091 := Oom.fuse_cancel _ _ _ _ _ _ q1089 q1090 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1092 := Oom.fuse_both _ _ _ _ _ _ q1091 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q1093 := Oom.fuse_neg _ _ _ _ _ _ q1092 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1088
                    have q1094 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
                    have q1095 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1096 := Oom.fuse_cancel _ _ _ _ _ _ q1095 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1097 := Oom.fuse_both _ _ _ _ _ _ q1096 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1098 := Oom.fuse_both _ _ _ _ _ _ q841 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                    have q1099 := Oom.fuse_pos _ _ _ _ _ _ q1098 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                    have q1100 := Oom.fuse_neg _ _ _ _ _ _ q1097 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1099
                    have q1101 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                      (Oom.eq_le _ _ q1094)) q1100
                    have q1102 := Oom.fuse_cancel _ _ _ _ _ _ q1039 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1103 := Oom.fuse_both _ _ _ _ _ _ q1102 Oom.dotU (Int.negSucc 2) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1104 := Oom.fuse_pos _ _ _ _ _ _ q1103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1067 (Oom.FM.Forward.toHolds _ _ q1101)
                    have q1105 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1106 := Oom.fuse_cancel _ _ _ _ _ _ q1105 q1090 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1107 := Oom.fuse_both _ _ _ _ _ _ q1106 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q1108 := Oom.fuse_neg _ _ _ _ _ _ q1107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1104
                    have q1109 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1090 (Oom.dot (Int.ofNat 1) q1081 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                      (Int.negSucc 0) q1090 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1075)) q1093 q1108
                    have q1110 := Oom.fuse_cancel _ _ _ _ _ _ q27 q1090 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1111 := Oom.fuse_both _ _ _ _ _ _ q1110 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                    have q1112 := Oom.fuse_pos _ _ _ _ _ _ q1111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1109)
                    have q1113 := Oom.fuse_left _ _ _ _ _ _ q21 q1090 (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q1114 := Oom.L (q1075 + 1)
                    have q1115 := Oom.fuse_cancel _ _ _ _ _ _ q1113 q1114 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1116 := Oom.fuse_both _ _ _ _ _ _ q1115 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q1117 := Oom.fuse_neg _ _ _ _ _ _ q1116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1112
                    have q1118 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1114 (Oom.dot (Int.ofNat 1) q1090 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                      (Int.negSucc 0) q1114 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q1076 q1117 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q174 q1114 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                      (@Eq.refl ℤ (Int.negSucc 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q173)
                    have q1119 := Oom.fuse_cancel _ _ _ _ _ _ q27 q1114 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1120 := Oom.fuse_both _ _ _ _ _ _ q1119 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                    have q1121 := Oom.fuse_pos _ _ _ _ _ _ q1120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1118)
                    have q1122 := Oom.fuse_left _ _ _ _ _ _ q21 q1114 (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q1123 := Oom.L (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : Signed (shellExp c) × Signed (fastExp c)) => Int.natAbs s.1.val) + OfNat.ofNat (nat_lit 1)))
                    have q1124 := Oom.fuse_cancel _ _ _ _ _ _ q1122 q1123 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1125 := Oom.fuse_both _ _ _ _ _ _ q1124 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                    have q1126 := Oom.fuse_neg _ _ _ _ _ _ q1125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1121
                    have q1127 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1123 (Oom.dot (Int.ofNat 1) q1114 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q1126
                    have q1128 := Oom.fuse_cancel _ _ _ _ _ _ q27 q1123 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1129 := Oom.fuse_both _ _ _ _ _ _ q1128 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                    have q1130 := Oom.fuse_pos _ _ _ _ _ _ q1129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1127)
                    have q1131 := Oom.fuse_left _ _ _ _ _ _ q21 q1123 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1132 := Oom.fuse_cancel _ _ _ _ _ _ q1131 (Oom.L (span fun (s : Signed (shellExp c) × Signed (fastExp c)) => Int.natAbs s.1.val)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1133 := Oom.fuse_both _ _ _ _ _ _ q1132 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                    have q1134 := Oom.fuse_neg _ _ _ _ _ _ q1133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1130
                    have q1135 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (span fun (s : Signed (shellExp c) × Signed (fastExp c)) => Int.natAbs s.1.val))
                      (Oom.dot (Int.ofNat (nat_lit 1)) q1123 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1134
                    have q1136 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.L (span fun (s : Signed (shellExp c) × Signed (fastExp c)) => Int.natAbs s.1.val)) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1137 := Oom.fuse_both _ _ _ _ _ _ q1136 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                    have q1138 := Oom.fuse_pos _ _ _ _ _ _ q1137 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1135)
                    have q1139 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L (span fun (s : Signed (shellExp c) × Signed (fastExp c)) => Int.natAbs s.1.val)) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1140 := Oom.fuse_cancel _ _ _ _ _ _ q1139 (Oom.L q9) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1141 := Oom.fuse_both _ _ _ _ _ _ q1140 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                    have q1142 := Oom.fuse_neg _ _ _ _ _ _ q1141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1138
                    have q1143 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L q9) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (span fun (s : Signed
                      (shellExp c) × Signed (fastExp c)) => Int.natAbs s.1.val)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le q9 _ q1073)) q1142
                    have q1144 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.L q9) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1145 := Oom.fuse_both _ _ _ _ _ _ q1144 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                    have q1146 := Oom.fuse_pos _ _ _ _ _ _ q1145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1143)
                    have q1147 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L q9) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1148 := Oom.fuse_cancel _ _ _ _ _ _ q1147 q1069 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1149 := Oom.fuse_both _ _ _ _ _ _ q1148 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                    have q1150 := Oom.fuse_neg _ _ _ _ _ _ q1149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1146
                    have q1151 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1069 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                      (Int.negSucc 0) q1069 (Oom.dot (Int.ofNat 1) (Oom.L q9) Oom.dotZ)))) _ q1037 q1072 q1150
                    have q1152 := Oom.fuse_cancel _ _ _ _ _ _ q27 q1069 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1153 := Oom.fuse_both _ _ _ _ _ _ q1152 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                    have q1154 := Oom.fuse_pos _ _ _ _ _ _ q1153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1151)
                    have q1155 := Oom.fuse_left _ _ _ _ _ _ q21 q1069 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1156 := Oom.fuse_cancel _ _ _ _ _ _ q1155 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1157 := Oom.fuse_both _ _ _ _ _ _ q1156 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                    have q1158 := Oom.fuse_neg _ _ _ _ _ _ q1157 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1154
                    have q1159 := @Eq.refl ℕ (span fun (s : Signed (shellExp c) × Signed (fastExp c)) => Int.natAbs s.2.val)
                    let q1160 := Nat.clog (OfNat.ofNat (nat_lit 2)) (peak fun (s : Signed (shellExp c) × Signed (fastExp c)) => Int.natAbs s.2.val)
                    let q1161 := max q1160 (Nat.clog 2 1)
                    have q1162 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1161 + 1)))
                    have q1165 := fun (q1163 : Signed (shellExp c) × Signed (fastExp c)) => Nat.le_trans (@Signed.bound (fastExp c) q1163.2) (Nat.le_refl (fastExp c))
                    have q1166 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q1165))
                    let q1167 := Oom.L q1160
                    have q1168 := Oom.fuse_cancel _ _ _ _ _ _ q982 q1167 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1169 := Oom.fuse_both _ _ _ _ _ _ q1168 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q1170 := Oom.fuse_neg _ _ _ _ _ _ q1169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q981
                    have q1171 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1167 q986))) _ q1166 q1170
                    have q1172 := Oom.fuse_cancel _ _ _ _ _ _ q27 q1167 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1173 := Oom.fuse_both _ _ _ _ _ _ q1172 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                    have q1174 := Oom.fuse_pos _ _ _ _ _ _ q1173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1171)
                    have q1175 := Oom.fuse_left _ _ _ _ _ _ q21 q1167 (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q1176 := Oom.L q1161
                    have q1177 := Oom.fuse_cancel _ _ _ _ _ _ q1175 q1176 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1178 := Oom.fuse_both _ _ _ _ _ _ q1177 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q1179 := Oom.fuse_neg _ _ _ _ _ _ q1178 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1174
                    have q1180 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1176 (Oom.dot (Int.ofNat 1) q1167 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                      (Int.negSucc 0) q1176 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1161)) q1179 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                      (@Oom.fuse_cancel _ _ _ _ _ _ q1105 q1176 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1104)
                    have q1181 := Oom.fuse_cancel _ _ _ _ _ _ q27 q1176 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1182 := Oom.fuse_both _ _ _ _ _ _ q1181 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                    have q1183 := Oom.fuse_pos _ _ _ _ _ _ q1182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1180)
                    have q1184 := Oom.fuse_left _ _ _ _ _ _ q21 q1176 (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q1185 := Oom.L (q1161 + 1)
                    have q1186 := Oom.fuse_cancel _ _ _ _ _ _ q1184 q1185 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1187 := Oom.fuse_both _ _ _ _ _ _ q1186 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q1188 := Oom.fuse_neg _ _ _ _ _ _ q1187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1183
                    have q1189 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1185 (Oom.dot (Int.ofNat 1) q1176 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                      (Int.negSucc 0) q1185 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q1162 q1188 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q174 q1185 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                      (@Eq.refl ℤ (Int.negSucc 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q173)
                    have q1190 := Oom.fuse_cancel _ _ _ _ _ _ q27 q1185 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1191 := Oom.fuse_both _ _ _ _ _ _ q1190 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                    have q1192 := Oom.fuse_pos _ _ _ _ _ _ q1191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1189)
                    have q1193 := Oom.fuse_left _ _ _ _ _ _ q21 q1185 (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q1194 := Oom.L (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : Signed (shellExp c) × Signed (fastExp c)) => Int.natAbs s.2.val) + OfNat.ofNat (nat_lit 1)))
                    have q1195 := Oom.fuse_cancel _ _ _ _ _ _ q1193 q1194 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1196 := Oom.fuse_both _ _ _ _ _ _ q1195 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                    have q1197 := Oom.fuse_neg _ _ _ _ _ _ q1196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1192
                    have q1198 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1194 (Oom.dot (Int.ofNat 1) q1185 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q1197
                    have q1199 := Oom.fuse_cancel _ _ _ _ _ _ q27 q1194 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1200 := Oom.fuse_both _ _ _ _ _ _ q1199 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                    have q1201 := Oom.fuse_pos _ _ _ _ _ _ q1200 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1198)
                    have q1202 := Oom.fuse_left _ _ _ _ _ _ q21 q1194 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1203 := Oom.fuse_cancel _ _ _ _ _ _ q1202 (Oom.L (span fun (s : Signed (shellExp c) × Signed (fastExp c)) => Int.natAbs s.2.val)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1204 := Oom.fuse_both _ _ _ _ _ _ q1203 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                    have q1205 := Oom.fuse_neg _ _ _ _ _ _ q1204 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1201
                    have q1206 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (span fun (s : Signed (shellExp c) × Signed (fastExp c)) => Int.natAbs s.2.val))
                      (Oom.dot (Int.ofNat (nat_lit 1)) q1194 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1205
                    have q1207 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.L (span fun (s : Signed (shellExp c) × Signed (fastExp c)) => Int.natAbs s.2.val)) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1208 := Oom.fuse_both _ _ _ _ _ _ q1207 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                    have q1209 := Oom.fuse_pos _ _ _ _ _ _ q1208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1206)
                    have q1210 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L (span fun (s : Signed (shellExp c) × Signed (fastExp c)) => Int.natAbs s.2.val)) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1211 := Oom.fuse_cancel _ _ _ _ _ _ q1210 (Oom.L q10) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1212 := Oom.fuse_both _ _ _ _ _ _ q1211 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                    have q1213 := Oom.fuse_neg _ _ _ _ _ _ q1212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1209
                    have q1214 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L q10) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (span fun (s : Signed
                      (shellExp c) × Signed (fastExp c)) => Int.natAbs s.2.val)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le q10 _ q1159)) q1213
                    have q1215 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.L q10) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1216 := Oom.fuse_both _ _ _ _ _ _ q1215 Oom.dotU (Int.negSucc 4) (Int.ofNat 4) (Int.negSucc 0) rfl
                    have q1217 := Oom.fuse_pos _ _ _ _ _ _ q1216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1214)
                    have q1218 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L q10) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1219 := Oom.fuse_cancel _ _ _ _ _ _ q1218 q1029 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1220 := Oom.fuse_both _ _ _ _ _ _ q1219 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                    have q1221 := Oom.fuse_neg _ _ _ _ _ _ q1220 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1217
                    have q1222 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1029 (Oom.dot (Int.ofNat 1) q1069 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                      (Int.negSucc 0) q1029 (Oom.dot (Int.ofNat 1) (Oom.L q10) Oom.dotZ)))) _ (And.left (@Oom.Laws.L_add_up _ q10 q11 rfl)) q1158 q1221
                    have q1223 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1224 := Oom.fuse_cancel _ _ _ _ _ _ q1223 q1029 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1225 := Oom.fuse_both _ _ _ _ _ _ q1224 Oom.dotU (Int.negSucc 15) (Int.ofNat 6) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                    have q1226 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L 1024) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1227 := Oom.fuse_both _ _ _ _ _ _ q1226 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) rfl
                    have q1228 := Oom.fuse_pos _ _ _ _ _ _ q1227 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1024 rfl 10 (@Eq.refl Bool true)))
                    have q1229 := Oom.fuse_pos _ _ _ _ _ _ q1225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1228 (Oom.FM.Forward.toHolds _ _ q1222)
                    have q1230 := Oom.fuse_neg _ _ _ _ _ _ q1036 rfl rfl rfl false false q1229
                    have q1231 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                      (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017)
                    have q1232 := Oom.fuse_cancel _ _ _ _ _ _ q1231 (Oom.V c.M) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1233 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016)
                    have q1234 := Oom.fuse_both _ _ _ _ _ _ q1232 Oom.dotU (Int.negSucc 16) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1233
                    have q1235 := Oom.fuse_pos _ _ _ _ _ _ q1234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q78
                    have q1236 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.negSucc 16) (Int.ofNat 0) (Int.negSucc 16) rfl
                    have q1237 := Oom.fuse_pos _ _ _ _ _ _ q1236 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1235 q121
                    have q1238 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.negSucc 16) (Int.ofNat 0) (Int.negSucc 16) rfl
                    have q1239 := Oom.fuse_pos _ _ _ _ _ _ q1238 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1237 q136
                    have q1240 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.negSucc 16) (Int.ofNat 0) (Int.negSucc 16) rfl
                    have q1241 := Oom.fuse_pos _ _ _ _ _ _ q1240 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1239 q151
                    have q1242 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.negSucc 16) (Int.ofNat 0) (Int.negSucc 16) rfl
                    have q1243 := Oom.fuse_pos _ _ _ _ _ _ q1242 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1241 q166
                    have q1244 := Oom.fuse_cancel _ _ _ _ _ _ q21 q1025 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1245 := Oom.fuse_both _ _ _ _ _ _ q1244 Oom.dotU (Int.negSucc 0) (Int.ofNat 16) (Int.negSucc 16) rfl
                    have q1246 := Oom.fuse_neg _ _ _ _ _ _ q1245 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1243
                    have q1247 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1032 q1230 q1246)
                    have q1248 := Oom.fuse_pos _ _ _ _ _ _ q1027 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1247
                    have q1249 := Oom.fuse_left _ _ _ _ _ _ q21 q1025 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1250 := Oom.fuse_cancel _ _ _ _ _ _ q1249 q22 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1251 := Oom.fuse_both _ _ _ _ _ _ q1250 Oom.dotU (Int.ofNat 1) (Int.ofNat 22) (Int.negSucc 20) (@Eq.refl ℤ (Int.negSucc 20))
                    have q1252 := Oom.fuse_neg _ _ _ _ _ _ q1251 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1248
                    have q1253 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q22 (Oom.dot (Int.ofNat 1) q850 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                      (Int.negSucc 0) q22 (Oom.dot (Int.ofNat 1) q1025 Oom.dotZ)))) _ q30 q1022 q1252
                    have q1254 := Oom.fuse_pos _ _ _ _ _ _ q29 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1253)
                    have q1255 := Oom.fuse_neg _ _ _ _ _ _ q25 rfl rfl rfl false false q1254
                    let q1257 := Oom.L q15
                    let q1258 := Oom.L (1 + q14)
                    have q1261 := fun (q1256 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1257 (Oom.dot (Int.ofNat 1) q1258 (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) Oom.dotZ))))) (q1259 : Oom.Miss false
                      (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1257 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ q15 rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1257 _ _ _
                      (@Oom.Order.step _ _ _ q1258 _ _ rfl) rfl) q1256) q1259
                    have q1262 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + q14)))
                    let q1263 := Nat.clog 2 (c.s ^ shield 400)
                    have q1264 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q179 + q1263))
                    let q1266 := Oom.L (q887 * shield 400)
                    have q1269 := fun (q1265 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1266 (Oom.dot (Int.ofNat 1) (Oom.L (shield 400)) q889)))) (q1267 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                      (Oom.dot (Int.negSucc 0) q1266 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q887 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1266 _ _ _ (@Oom.Order.step _ _ _ _ _ q889 rfl) rfl) q1265) q1267
                    have q1270 := Oom.fuse_cancel _ _ _ _ _ _ q916 (Oom.L (shield 400)) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1271 := Oom.fuse_both _ _ _ _ _ _ q1270 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1272 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 400)) Oom.dotZ)) (Oom.Laws.L_num_up _ _ (shield_eq 400) 9 rfl)
                    have q1273 := Oom.fuse_pos _ _ _ _ _ _ q1271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q915 q1272
                    have q1274 := Oom.fuse_left _ _ _ _ _ _ q893 (Oom.L (shield 400)) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1275 := Oom.fuse_cancel _ _ _ _ _ _ q1274 q1266 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1276 := Oom.fuse_both _ _ _ _ _ _ q1275 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
                    have q1277 := Oom.fuse_neg _ _ _ _ _ _ q1276 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1273
                    have q1278 := Oom.FM.Forward.lift2 _ _ _ q1269 q1277 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q413 q1266 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 9)))
                      (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q936)
                    have q1279 := Oom.fuse_cancel _ _ _ _ _ _ q417 q1266 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1280 := Oom.fuse_both _ _ _ _ _ _ q1279 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) rfl
                    have q1281 := Oom.fuse_pos _ _ _ _ _ _ q1280 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1278)
                    have q1282 := Oom.fuse_left _ _ _ _ _ _ q413 q1266 (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q1283 := Oom.L q1263
                    have q1284 := Oom.fuse_cancel _ _ _ _ _ _ q1282 q1283 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1285 := Oom.fuse_both _ _ _ _ _ _ q1284 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
                    have q1286 := Oom.fuse_neg _ _ _ _ _ _ q1285 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1281
                    have q1287 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1283 (Oom.dot (Int.ofNat 1) q1266 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1263 _ (@Oom.C.pow _ _)) q1286
                    have q1288 := Oom.fuse_cancel _ _ _ _ _ _ q548 q1283 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1289 := Oom.fuse_both _ _ _ _ _ _ q1288 Oom.dotU (Int.negSucc 1) (Int.ofNat 9) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                    have q1290 := Oom.fuse_pos _ _ _ _ _ _ q1289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q885 (Oom.FM.Forward.toHolds _ _ q1287)
                    have q1291 := Oom.fuse_left _ _ _ _ _ _ q21 q1283 (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q1292 := Oom.L (q179 + q1263)
                    have q1293 := Oom.fuse_cancel _ _ _ _ _ _ q1291 q1292 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1294 := Oom.fuse_both _ _ _ _ _ _ q1293 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                    have q1295 := Oom.fuse_neg _ _ _ _ _ _ q1294 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1290
                    have q1296 := Oom.fuse_cancel _ _ _ _ _ _ q779 q1292 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1297 := Oom.fuse_both _ _ _ _ _ _ q1296 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                    have q1298 := Oom.fuse_neg _ _ _ _ _ _ q1297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q778
                    have q1299 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1292 q783))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1292 (Oom.dot
                      (Int.ofNat 1) q1283 Oom.dotZ)))) _ (And.left q1264) q1298 q1295
                    have q1300 := Oom.fuse_cancel _ _ _ _ _ _ q27 q1292 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1301 := Oom.fuse_both _ _ _ _ _ _ q1300 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                    have q1302 := Oom.fuse_pos _ _ _ _ _ _ q1301 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1299)
                    have q1303 := Oom.fuse_left _ _ _ _ _ _ q21 q1292 (Int.ofNat 1) (Int.ofNat 1) rfl
                    let q1304 := Oom.L (Nat.clog 2 (c.E * c.s ^ shield 400))
                    have q1305 := Oom.fuse_cancel _ _ _ _ _ _ q1303 q1304 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1306 := Oom.fuse_both _ _ _ _ _ _ q1305 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q1307 := Oom.fuse_neg _ _ _ _ _ _ q1306 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1302
                    have q1308 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1304 (Oom.dot (Int.ofNat 1) q1292 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ _)) q1307
                    have q1309 := Oom.fuse_cancel _ _ _ _ _ _ q27 q1304 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1310 := Oom.fuse_both _ _ _ _ _ _ q1309 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                    have q1311 := Oom.fuse_pos _ _ _ _ _ _ q1310 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1308)
                    have q1312 := Oom.fuse_left _ _ _ _ _ _ q21 q1304 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1313 := Oom.fuse_cancel _ _ _ _ _ _ q1312 (Oom.L q14) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1314 := Oom.fuse_both _ _ _ _ _ _ q1313 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q1315 := Oom.fuse_neg _ _ _ _ _ _ q1314 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1311
                    have q1316 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q14) (Oom.dot (Int.ofNat 1) q1304 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q14 _ (@Oom.Push.cLog _ _
                      (@Oom.eq_le _ _ rfl))) q1315
                    have q1317 := Oom.fuse_cancel _ _ _ _ _ _ q27 (Oom.L q14) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1318 := Oom.fuse_both _ _ _ _ _ _ q1317 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                    have q1319 := Oom.fuse_pos _ _ _ _ _ _ q1318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1316)
                    have q1320 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.L q14) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1321 := Oom.fuse_cancel _ _ _ _ _ _ q1320 q1258 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1322 := Oom.fuse_both _ _ _ _ _ _ q1321 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q1323 := Oom.fuse_neg _ _ _ _ _ _ q1322 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1319
                    have q1324 := Oom.fuse_cancel _ _ _ _ _ _ q174 q1258 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1325 := Oom.fuse_both _ _ _ _ _ _ q1324 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                    have q1326 := Oom.fuse_neg _ _ _ _ _ _ q1325 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q173
                    have q1327 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1258 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                      (Int.negSucc 0) q1258 (Oom.dot (Int.ofNat 1) (Oom.L q14) Oom.dotZ)))) _ q1262 q1326 q1323
                    have q1328 := Oom.fuse_cancel _ _ _ _ _ _ q811 q1258 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1329 := Oom.fuse_both _ _ _ _ _ _ q1328 Oom.dotU (Int.negSucc 19) (Int.ofNat 4) (Int.negSucc 15) (@Eq.refl ℤ (Int.negSucc 15))
                    have q1330 := Oom.fuse_pos _ _ _ _ _ _ q1329 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q46 (Oom.FM.Forward.toHolds _ _ q1327)
                    have q1331 := Oom.fuse_left _ _ _ _ _ _ q39 q1258 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1332 := Oom.fuse_cancel _ _ _ _ _ _ q1331 q1257 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1333 := Oom.fuse_both _ _ _ _ _ _ q1332 Oom.dotU (Int.ofNat 0) (Int.ofNat 20) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                    have q1334 := Oom.fuse_neg _ _ _ _ _ _ q1333 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1330
                    have q1335 := Oom.FM.Forward.lift2 _ _ _ q1261 q1334 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q21 q1257 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 20)))
                      (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q828)
                    have q1336 := Oom.fuse_cancel _ _ _ _ _ _ q684 q20 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                    have q1337 := Oom.fuse_cancel _ _ _ _ _ _ q1336 q1257 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1338 := Oom.fuse_both _ _ _ _ _ _ q1337 Oom.dotU (Int.negSucc 21) (Int.ofNat 20) (Int.negSucc 0) rfl
                    have q1339 := Oom.fuse_pos _ _ _ _ _ _ q1338 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1335)
                    have q1340 := Oom.fuse_left _ _ _ _ _ _ q21 q1257 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1341 := Oom.fuse_cancel _ _ _ _ _ _ q1340 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1342 := Oom.fuse_both _ _ _ _ _ _ q1341 Oom.dotU (Int.ofNat 1) (Int.ofNat 23) (Int.negSucc 21) (@Eq.refl ℤ (Int.negSucc 21))
                    have q1343 := Oom.fuse_neg _ _ _ _ _ _ q1342 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1339
                    let q1344 := Oom.V c.dT
                    have q1345 := Oom.fuse_right _ _ _ _ _ _ q26 q49 (Int.ofNat 4) (Int.ofNat 4) rfl
                    have q1346 := Oom.fuse_cancel _ _ _ _ _ _ q1345 q20 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                    let q1347 := Oom.V c.dJ
                    have q1348 := Oom.fuse_right _ _ _ _ _ _ q1346 q1347 (Int.ofNat 10) (Int.ofNat 10) rfl
                    have q1349 := Oom.fuse_right _ _ _ _ _ _ q1348 q1344 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    let q1350 := Oom.V c.h
                    have q1351 := Oom.fuse_right _ _ _ _ _ _ q1349 q1350 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1352 := Oom.fuse_cancel _ _ _ _ _ _ q1351 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1353 := Oom.fuse_both _ _ _ _ _ _ q1352 Oom.dotU (Int.ofNat 23) (Int.ofNat 0) (Int.ofNat 23) rfl
                    have q1354 := Oom.fuse_left _ _ _ _ _ _ q26 q49 (Int.ofNat 4) (Int.ofNat 4) rfl
                    have q1355 := Oom.fuse_left _ _ _ _ _ _ q1354 q1347 (Int.ofNat 10) (Int.ofNat 10) rfl
                    have q1356 := Oom.fuse_both _ _ _ _ _ _ q1355 q1344 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                    have q1357 := Oom.fuse_cancel _ _ _ _ _ _ q1356 q1350 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1358 := Oom.fuse_both _ _ _ _ _ _ q1357 Oom.dotU (Int.ofNat 23) (Int.ofNat 0) (Int.ofNat 23) rfl
                    have q1359 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
                    have q1360 := Oom.fuse_left _ _ _ _ _ _ q1359 q49 (Int.ofNat 4) (Int.ofNat 4) rfl
                    have q1361 := Oom.fuse_both _ _ _ _ _ _ q1360 q1347 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                    have q1362 := Oom.fuse_cancel _ _ _ _ _ _ q1361 q1344 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
                    have q1363 := Oom.fuse_both _ _ _ _ _ _ q1362 Oom.dotU (Int.ofNat 23) (Int.ofNat 0) (Int.ofNat 23) rfl
                    have q1364 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990) (Int.ofNat 1)
                    have q1365 := Oom.fuse_left _ _ _ _ _ _ q1364 q49 (Int.ofNat 4) (Int.ofNat 4) rfl
                    have q1366 := Oom.fuse_right _ _ _ _ _ _ q1365 q20 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989999999999999999999) rfl
                    have q1367 := Oom.fuse_cancel _ _ _ _ _ _ q1366 q1347 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1368 := Oom.fuse_both _ _ _ _ _ _ q1367 Oom.dotU (Int.ofNat 23) (Int.ofNat 0) (Int.ofNat 23) rfl
                    have q1369 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000000000) (Int.ofNat 1)
                    have q1370 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999989999999999999999999999999999999999995)
                    have q1371 := Oom.fuse_both _ _ _ _ _ _ q1369 q49 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989999999999999999999999999999999999995) q1370
                    have q1372 := Oom.fuse_cancel _ _ _ _ _ _ q1371 q20 (Int.negSucc 1000000000000000000999999999999999989999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1373 := Oom.fuse_both _ _ _ _ _ _ q1372 Oom.dotU (Int.ofNat 23) (Int.ofNat 0) (Int.ofNat 23) (@Eq.refl ℤ (Int.ofNat 23))
                    have q1374 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999989999999999999999999999999999999999996) (Int.ofNat 1)
                    have q1375 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999989999999999999999999999999999999999995999999999999999999)
                    have q1376 := Oom.fuse_right _ _ _ _ _ _ q1374 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989999999999999999999999999999999999995999999999999999999) q1375
                    have q1377 := Oom.fuse_cancel _ _ _ _ _ _ q1376 q49 (Int.negSucc 1000000000000000000999999999999999989999999999999999999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1378 := Oom.fuse_both _ _ _ _ _ _ q1377 Oom.dotU (Int.ofNat 23) (Int.ofNat 0) (Int.ofNat 23) (@Eq.refl ℤ (Int.ofNat 23))
                    have q1379 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999989999999999999999999999999999999999996000000000000000000) (Int.ofNat 1)
                    have q1380 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999989999999999999999999999999999999999995999999999999999999999999999999999999)
                    have q1381 := Oom.fuse_right _ _ _ _ _ _ q1379 (Oom.V c.R) (Int.negSucc 999999999999999999)
                      (Int.negSucc 1000000000000000000999999999999999989999999999999999999999999999999999995999999999999999999999999999999999999) q1380
                    have q1382 := Oom.fuse_cancel _ _ _ _ _ _ q1381 (Oom.V c.dS) (Int.negSucc 1000000000000000000999999999999999989999999999999999999999999999999999995999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1383 := Oom.fuse_both _ _ _ _ _ _ q1382 Oom.dotU (Int.ofNat 23) (Int.ofNat 0) (Int.ofNat 23) (@Eq.refl ℤ (Int.ofNat 23))
                    have q1384 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999989999999999999999999999999999999999996000000000000000000000000000000000000) (Int.ofNat 1)
                    have q1385 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999989999999999999999999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                    have q1386 := Oom.fuse_right _ _ _ _ _ _ q1384 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999)
                      (Int.negSucc 1000000000000000000999999999999999989999999999999999999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q1385
                    have q1387 := Oom.fuse_cancel _ _ _ _ _ _ q1386 (Oom.V c.R) (Int.negSucc 1000000000000000000999999999999999989999999999999999999999999999999999995999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                      (Int.ofNat 0))
                    have q1388 := Oom.fuse_both _ _ _ _ _ _ q1387 Oom.dotU (Int.ofNat 23) (Int.ofNat 0) (Int.ofNat 23) (@Eq.refl ℤ (Int.ofNat 23))
                    have q1389 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999989999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                      (Int.ofNat 1000000000000000000999999999999999989999999999999999999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999999999999999999977)
                    have q1390 := Oom.fuse_cancel _ _ _ _ _ _ q1389 (Oom.V c.M) (Int.negSucc 1000000000000000000999999999999999989999999999999999999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                      (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1391 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999989999999999999999999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999999999999999999976)
                    have q1392 := Oom.fuse_both _ _ _ _ _ _ q1390 Oom.dotU (Int.ofNat 23) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1391
                    have q1393 := Oom.fuse_pos _ _ _ _ _ _ q1392 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q78
                    have q1394 := Oom.fuse_pos _ _ _ _ _ _ q1388 rfl rfl rfl true _ q1393 q121
                    have q1395 := Oom.fuse_pos _ _ _ _ _ _ q1383 rfl rfl rfl true _ q1394 q136
                    have q1396 := Oom.fuse_pos _ _ _ _ _ _ q1378 rfl rfl rfl true _ q1395 q151
                    have q1397 := Oom.fuse_pos _ _ _ _ _ _ q1373 rfl rfl rfl true _ q1396 q166
                    have q1400 := fun (q1398 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1347 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (dJ_lower c)
                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q1347 _ _ rfl) q1398)
                    have q1401 := Oom.fuse_right _ _ _ _ _ _ q19 q20 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                    have q1402 := Oom.fuse_left _ _ _ _ _ _ q1401 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1403 := Oom.fuse_cancel _ _ _ _ _ _ q1402 q1347 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1404 := Oom.fuse_both _ _ _ _ _ _ q1403 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1405 := Oom.fuse_cancel _ _ _ _ _ _ q26 q20 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                    have q1406 := Oom.fuse_cancel _ _ _ _ _ _ q1405 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1407 := Oom.fuse_both _ _ _ _ _ _ q1406 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1408 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q20 Oom.dotZ)))
                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                    have q1409 := Oom.fuse_pos _ _ _ _ _ _ q1407 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1408
                    have q1410 := Oom.fuse_neg _ _ _ _ _ _ q1404 rfl rfl rfl false false q1409
                    have q1411 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1400 q1410)
                    have q1412 := Oom.fuse_pos _ _ _ _ _ _ q1368 rfl rfl rfl true _ q1397 q1411
                    have q1415 := fun (q1413 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1344 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dJ)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (dT_lower c)
                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q1344 _ _ rfl) q1413)
                    have q1416 := Oom.fuse_right _ _ _ _ _ _ q19 q1347 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                    have q1417 := Oom.fuse_left _ _ _ _ _ _ q1416 (Oom.V (shield 1000000000000000000 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1418 := Oom.fuse_cancel _ _ _ _ _ _ q1417 q1344 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1419 := Oom.fuse_both _ _ _ _ _ _ q1418 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1420 := Oom.fuse_cancel _ _ _ _ _ _ q26 q1347 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                    have q1421 := Oom.fuse_cancel _ _ _ _ _ _ q1420 (Oom.V (shield 1000000000000000000 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1422 := Oom.fuse_both _ _ _ _ _ _ q1421 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1423 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dJ)) (Oom.dot (Int.negSucc 999999999999999999) q1347 Oom.dotZ)))
                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                    have q1424 := Oom.fuse_pos _ _ _ _ _ _ q1422 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1423
                    have q1425 := Oom.fuse_neg _ _ _ _ _ _ q1419 rfl rfl rfl false false q1424
                    have q1426 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1415 q1425)
                    have q1427 := Oom.fuse_pos _ _ _ _ _ _ q1363 rfl rfl rfl true _ q1412 q1426
                    have q1430 := fun (q1428 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1350 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dT)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (h_lower c)
                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q1350 _ _ rfl) q1428)
                    have q1431 := Oom.fuse_right _ _ _ _ _ _ q19 q1344 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                    have q1432 := Oom.fuse_left _ _ _ _ _ _ q1431 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1433 := Oom.fuse_cancel _ _ _ _ _ _ q1432 q1350 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1434 := Oom.fuse_both _ _ _ _ _ _ q1433 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1435 := Oom.fuse_cancel _ _ _ _ _ _ q26 q1344 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                    have q1436 := Oom.fuse_cancel _ _ _ _ _ _ q1435 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1437 := Oom.fuse_both _ _ _ _ _ _ q1436 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1438 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dT)) (Oom.dot (Int.negSucc 999999999999999999) q1344 Oom.dotZ)))
                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                    have q1439 := Oom.fuse_pos _ _ _ _ _ _ q1437 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1438
                    have q1440 := Oom.fuse_neg _ _ _ _ _ _ q1434 rfl rfl rfl false false q1439
                    have q1441 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1430 q1440)
                    have q1442 := Oom.fuse_pos _ _ _ _ _ _ q1358 rfl rfl rfl true _ q1427 q1441
                    let q1444 := Oom.L (c.E / c.H)
                    have q1447 := Oom.fuse_right _ _ _ _ _ _ q19 q49 (Int.ofNat 4) (Int.negSucc 3) rfl
                    have q1448 := Oom.fuse_right _ _ _ _ _ _ q1447 q20 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                    have q1449 := Oom.fuse_right _ _ _ _ _ _ q1448 q1347 (Int.ofNat 10) (Int.negSucc 9) rfl
                    have q1450 := Oom.fuse_right _ _ _ _ _ _ q1449 q1344 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                    have q1451 := Oom.fuse_right _ _ _ _ _ _ q1450 q1350 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1452 := Oom.fuse_left _ _ _ _ _ _ q1451 q1444 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1453 := Oom.fuse_cancel _ _ _ _ _ _ q1452 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1454 := Oom.fuse_both _ _ _ _ _ _ q1453 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1455 := Oom.fuse_cancel _ _ _ _ _ _ q26 q49 (Int.negSucc 3) (Int.ofNat 4) rfl
                    have q1456 := Oom.fuse_cancel _ _ _ _ _ _ q1455 q20 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                    have q1457 := Oom.fuse_cancel _ _ _ _ _ _ q1456 q1347 (Int.negSucc 9) (Int.ofNat 10) rfl
                    have q1458 := Oom.fuse_cancel _ _ _ _ _ _ q1457 q1344 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1459 := Oom.fuse_cancel _ _ _ _ _ _ q1458 q1350 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1460 := Oom.fuse_cancel _ _ _ _ _ _ q1459 q1444 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1461 := Oom.fuse_both _ _ _ _ _ _ q1460 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1464 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                    have q1465 := Oom.binary_eq _ _ (T_eq c) (Binary.pow c.dT q1464)
                    have q1466 := Oom.binary_eq _ _ (p_eq c) (Binary.pow c.dp q1464)
                    have q1467 := Oom.binary_eq _ _ (h_eq c) (Binary.pow (shield 10000) q1466)
                    have q1468 := Oom.binary_eq _ _ (s_eq c) (Binary.pow c.S q1464)
                    have q1469 := Binary.div (Binary.mul (Binary.pow c.h q1464) q1467) (Binary.pow 4 q1468)
                    have q1470 := Binary.mul q1465 (Oom.binary_eq _ _ (P_eq c) q1469)
                    have q1471 := Oom.binary_eq _ _ (H_eq c) (Binary.pow c.dH q1464)
                    have q1473 := fun (q1462 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1444 (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) (Oom.L c.E) Oom.dotZ))))) (q1463 : Oom.Miss false
                      (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.H) Oom.dotZ))) => Oom.Laws.L_div_exact _ _ _ rfl (Oom.binary_eq _ _ (E_eq c) q1470) q1471 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1444 _ _ _
                      (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1462) q1463
                    have q1474 := Oom.fuse_left _ _ _ _ _ _ q1451 (Oom.L c.E) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1475 := Oom.fuse_left _ _ _ _ _ _ q1474 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                    have q1476 := Oom.fuse_cancel _ _ _ _ _ _ q1475 q1444 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1477 := Oom.fuse_both _ _ _ _ _ _ q1476 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1478 := Oom.fuse_left _ _ _ _ _ _ q26 q49 (Int.negSucc 3) (Int.negSucc 3) rfl
                    have q1479 := Oom.fuse_left _ _ _ _ _ _ q1478 q20 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                    have q1480 := Oom.fuse_cancel _ _ _ _ _ _ q1479 q1347 (Int.negSucc 9) (Int.ofNat 10) rfl
                    have q1481 := Oom.fuse_left _ _ _ _ _ _ q1480 q1344 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                    have q1482 := Oom.fuse_left _ _ _ _ _ _ q1481 q1350 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1483 := Oom.fuse_left _ _ _ _ _ _ q1482 (Oom.L c.E) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1484 := Oom.fuse_cancel _ _ _ _ _ _ q1483 (Oom.L c.H) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1485 := Oom.fuse_both _ _ _ _ _ _ q1484 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1486 := Oom.fuse_cancel _ _ _ _ _ _ q1456 q1344 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1487 := Oom.fuse_cancel _ _ _ _ _ _ q1486 q1350 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1488 := Oom.fuse_cancel _ _ _ _ _ _ q1487 (Oom.L c.E) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1489 := Oom.fuse_both _ _ _ _ _ _ q1488 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    let q1491 := Oom.L (c.T * c.P)
                    have q1493 := fun (q1490 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.E) (Oom.dot (Int.negSucc 0) q1491 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (E_eq c)))
                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1491 _ _ _ rfl) q1490)
                    have q1494 := Oom.fuse_right _ _ _ _ _ _ q1448 q1344 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1495 := Oom.fuse_right _ _ _ _ _ _ q1494 q1350 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                    have q1496 := Oom.fuse_left _ _ _ _ _ _ q1495 q1491 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1497 := Oom.fuse_cancel _ _ _ _ _ _ q1496 (Oom.L c.E) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1498 := Oom.fuse_both _ _ _ _ _ _ q1497 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    let q1500 := Oom.L c.P
                    have q1504 := fun (q1499 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1491 (Oom.dot (Int.negSucc 0) q1500 (Oom.dot (Int.negSucc 0) (Oom.L c.T) Oom.dotZ))))) (q1501 : Oom.Miss false (Oom.dot
                      (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.T) Oom.dotZ))) (q1502 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1500 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1491 _ _ _ (@Oom.Order.step _ _ _ q1500 _ _ rfl) rfl) q1499) q1501 q1502
                    have q1505 := Oom.fuse_left _ _ _ _ _ _ q1494 (Oom.L c.T) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1506 := Oom.fuse_right _ _ _ _ _ _ q1505 q1350 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                    have q1507 := Oom.fuse_left _ _ _ _ _ _ q1506 q1500 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1508 := Oom.fuse_cancel _ _ _ _ _ _ q1507 q1491 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1509 := Oom.fuse_both _ _ _ _ _ _ q1508 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1510 := Oom.fuse_left _ _ _ _ _ _ q1456 q1344 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1511 := Oom.fuse_left _ _ _ _ _ _ q1510 (Oom.L c.T) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1512 := Oom.fuse_cancel _ _ _ _ _ _ q1511 q1350 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1513 := Oom.fuse_cancel _ _ _ _ _ _ q1512 q1500 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1514 := Oom.fuse_both _ _ _ _ _ _ q1513 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1517 := fun (q1515 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.T) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                      (Oom.eq_bwd _ _ (T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q1515)
                    have q1518 := Oom.fuse_right _ _ _ _ _ _ q19 q1344 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1519 := Oom.fuse_left _ _ _ _ _ _ q1518 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1520 := Oom.fuse_cancel _ _ _ _ _ _ q1519 (Oom.L c.T) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1521 := Oom.fuse_both _ _ _ _ _ _ q1520 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1522 := Oom.fuse_cancel _ _ _ _ _ _ q26 q1344 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1523 := Oom.fuse_cancel _ _ _ _ _ _ q1522 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1524 := Oom.fuse_both _ _ _ _ _ _ q1523 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1525 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                    have q1526 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.negSucc 0) q1344 Oom.dotZ)) :) q1525
                    have q1527 := Oom.fuse_pos _ _ _ _ _ _ q1524 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1526
                    have q1528 := Oom.fuse_neg _ _ _ _ _ _ q1521 rfl rfl rfl false false q1527
                    have q1529 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1517 q1528)
                    have q1530 := Oom.fuse_cancel _ _ _ _ _ _ q1522 (Oom.L c.T) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1531 := Oom.fuse_both _ _ _ _ _ _ q1530 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1532 := Oom.fuse_pos _ _ _ _ _ _ q1531 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1529
                    let q1534 := Oom.L q738
                    have q1536 := fun (q1533 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1500 (Oom.dot (Int.negSucc 0) q1534 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (P_eq c)))
                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1534 q1500 _ _ rfl) q1533)
                    have q1537 := Oom.fuse_right _ _ _ _ _ _ q1448 q1350 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1538 := Oom.fuse_left _ _ _ _ _ _ q1537 q1534 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1539 := Oom.fuse_cancel _ _ _ _ _ _ q1538 q1500 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1540 := Oom.fuse_both _ _ _ _ _ _ q1539 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    let q1542 := Oom.L (c.s ^ 4)
                    let q1543 := Oom.L q728
                    let q1545 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1542 Oom.dotZ)
                    have q1547 := fun (q1541 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1534 (Oom.dot (Int.ofNat 1) q1542 (Oom.dot (Int.negSucc 0) q1543 Oom.dotZ))))) (q1544 : Oom.Miss false q1545) =>
                      Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul (Binary.pow c.h q1464) q1467) (Binary.pow 4 q1468) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1534 _ _ _ (@Oom.Order.step _ _ q1543 q1542 _ _ rfl) rfl) q1541) q1544
                    have q1548 := Oom.fuse_left _ _ _ _ _ _ q1537 q1543 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1549 := Oom.fuse_left _ _ _ _ _ _ q1548 q1542 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                    have q1550 := Oom.fuse_cancel _ _ _ _ _ _ q1549 q1534 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1551 := Oom.fuse_both _ _ _ _ _ _ q1550 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1552 := Oom.fuse_left _ _ _ _ _ _ q1455 q20 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                    have q1553 := Oom.fuse_left _ _ _ _ _ _ q1552 q1350 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1554 := Oom.fuse_left _ _ _ _ _ _ q1553 q1543 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1555 := Oom.fuse_cancel _ _ _ _ _ _ q1554 q1542 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1556 := Oom.fuse_both _ _ _ _ _ _ q1555 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1557 := Oom.fuse_cancel _ _ _ _ _ _ q26 q20 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                    have q1558 := Oom.fuse_cancel _ _ _ _ _ _ q1557 q1350 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1559 := Oom.fuse_cancel _ _ _ _ _ _ q1558 q1543 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1560 := Oom.fuse_both _ _ _ _ _ _ q1559 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    let q1562 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.h)) Oom.dotZ
                    have q1566 := fun (q1561 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1543 (Oom.dot (Int.negSucc 0) q525 q1562)))) (q1563 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1562))
                      (q1564 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q525 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1543 _ _ _
                      (@Oom.Order.step _ _ _ q525 _ q1562 rfl) rfl) q1561) q1563 q1564
                    have q1567 := Oom.fuse_right _ _ _ _ _ _ q19 q20 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                    have q1568 := Oom.fuse_right _ _ _ _ _ _ q1567 q1350 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1569 := Oom.fuse_left _ _ _ _ _ _ q1568 (Oom.L (2 ^ c.h) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1570 := Oom.fuse_left _ _ _ _ _ _ q1569 q525 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1571 := Oom.fuse_cancel _ _ _ _ _ _ q1570 q1543 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1572 := Oom.fuse_both _ _ _ _ _ _ q1571 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1573 := Oom.fuse_left _ _ _ _ _ _ q1557 q1350 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1574 := Oom.fuse_left _ _ _ _ _ _ q1573 (Oom.L (2 ^ c.h) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1575 := Oom.fuse_cancel _ _ _ _ _ _ q1574 q525 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1576 := Oom.fuse_both _ _ _ _ _ _ q1575 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1577 := Oom.fuse_cancel _ _ _ _ _ _ q26 q1350 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1578 := Oom.fuse_cancel _ _ _ _ _ _ q1577 (Oom.L (2 ^ c.h) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1579 := Oom.fuse_both _ _ _ _ _ _ q1578 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1580 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.h :))
                    have q1581 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.h)) (Oom.dot (Int.negSucc 0) q1350 Oom.dotZ)) :) q1580
                    have q1582 := Oom.fuse_pos _ _ _ _ _ _ q1579 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1581
                    have q1585 := fun (q1583 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q525 q519))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (h_eq c))) (@Oom.Order.restore _ _ _ _
                      (@Oom.Order.step _ _ q484 q525 _ q519 rfl) q1583)
                    have q1586 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                    have q1587 := Oom.fuse_right _ _ _ _ _ _ q481 q20 (Int.negSucc 9999) (Int.ofNat 1) rfl
                    have q1588 := Oom.fuse_left _ _ _ _ _ _ q1587 (Oom.L c.p) (Int.negSucc 9999) (Int.negSucc 0) rfl
                    have q1589 := Oom.fuse_cancel _ _ _ _ _ _ q1588 q484 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1590 := Oom.fuse_both _ _ _ _ _ _ q1589 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1593 := fun (q1591 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                      (Oom.eq_bwd _ _ (p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q1591)
                    have q1594 := Oom.fuse_right _ _ _ _ _ _ q19 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1595 := Oom.fuse_left _ _ _ _ _ _ q1594 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1596 := Oom.fuse_cancel _ _ _ _ _ _ q1595 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1597 := Oom.fuse_both _ _ _ _ _ _ q1596 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1598 := Oom.fuse_cancel _ _ _ _ _ _ q26 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1599 := Oom.fuse_cancel _ _ _ _ _ _ q1598 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1600 := Oom.fuse_both _ _ _ _ _ _ q1599 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1601 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                    have q1602 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q20 Oom.dotZ)) :) q1601
                    have q1603 := Oom.fuse_pos _ _ _ _ _ _ q1600 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1602
                    have q1604 := Oom.fuse_neg _ _ _ _ _ _ q1597 rfl rfl rfl false false q1603
                    have q1605 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1593 q1604)
                    have q1606 := Oom.fuse_cancel _ _ _ _ _ _ q1598 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1607 := Oom.fuse_both _ _ _ _ _ _ q1606 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1608 := Oom.fuse_pos _ _ _ _ _ _ q1607 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1605
                    have q1609 := Oom.fuse_neg _ _ _ _ _ _ q1590 rfl rfl rfl false false q1608
                    have q1610 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q484 (Oom.dot (Int.negSucc 9999) (Oom.L c.p) Oom.dotZ)))) _ q1586 q1609
                    have q1611 := Oom.fuse_cancel _ _ _ _ _ _ q1557 q484 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1612 := Oom.fuse_both _ _ _ _ _ _ q1611 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1613 := Oom.fuse_pos _ _ _ _ _ _ q1612 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1610)
                    have q1614 := Oom.fuse_left _ _ _ _ _ _ q1567 q484 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1615 := Oom.fuse_cancel _ _ _ _ _ _ q1614 q525 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1616 := Oom.fuse_both _ _ _ _ _ _ q1615 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1617 := Oom.fuse_neg _ _ _ _ _ _ q1616 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1613
                    have q1618 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1585 q1617)
                    have q1619 := Oom.fuse_pos _ _ _ _ _ _ q1576 rfl rfl rfl true _ q1582 q1618
                    have q1620 := Oom.fuse_neg _ _ _ _ _ _ q1572 rfl rfl rfl false false q1619
                    have q1621 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                    have q1622 := Oom.fuse_right _ _ _ _ _ _ q1621 q1347 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                    have q1623 := Oom.fuse_cancel _ _ _ _ _ _ q1622 q1344 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                    have q1624 := Oom.fuse_both _ _ _ _ _ _ q1623 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1625 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                    have q1626 := Oom.fuse_right _ _ _ _ _ _ q1625 q20 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                    have q1627 := Oom.fuse_cancel _ _ _ _ _ _ q1626 q1347 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1628 := Oom.fuse_both _ _ _ _ _ _ q1627 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1629 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                    have q1630 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                    have q1631 := Oom.fuse_right _ _ _ _ _ _ q1629 q49 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q1630
                    have q1632 := Oom.fuse_cancel _ _ _ _ _ _ q1631 q20 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1633 := Oom.fuse_both _ _ _ _ _ _ q1632 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1634 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                    have q1635 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                    have q1636 := Oom.fuse_right _ _ _ _ _ _ q1634 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q1635
                    have q1637 := Oom.fuse_cancel _ _ _ _ _ _ q1636 q49 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1638 := Oom.fuse_both _ _ _ _ _ _ q1637 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1639 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                    have q1640 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                    have q1641 := Oom.fuse_right _ _ _ _ _ _ q1639 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q1640
                    have q1642 := Oom.fuse_cancel _ _ _ _ _ _ q1641 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1643 := Oom.fuse_both _ _ _ _ _ _ q1642 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1644 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                    have q1645 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                    have q1646 := Oom.fuse_right _ _ _ _ _ _ q1644 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999)
                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q1645
                    have q1647 := Oom.fuse_cancel _ _ _ _ _ _ q1646 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                      (Int.ofNat 0))
                    have q1648 := Oom.fuse_both _ _ _ _ _ _ q1647 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1649 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                    have q1650 := Oom.fuse_cancel _ _ _ _ _ _ q1649 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                      (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1651 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                    have q1652 := Oom.fuse_both _ _ _ _ _ _ q1650 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1651
                    have q1653 := Oom.fuse_pos _ _ _ _ _ _ q1652 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q78
                    have q1654 := Oom.fuse_pos _ _ _ _ _ _ q1648 rfl rfl rfl false _ q1653 q121
                    have q1655 := Oom.fuse_pos _ _ _ _ _ _ q1643 rfl rfl rfl false _ q1654 q136
                    have q1656 := Oom.fuse_pos _ _ _ _ _ _ q1638 rfl rfl rfl false _ q1655 q151
                    have q1657 := Oom.fuse_pos _ _ _ _ _ _ q1633 rfl rfl rfl false _ q1656 q166
                    have q1658 := Oom.fuse_pos _ _ _ _ _ _ q1628 rfl rfl rfl false _ q1657 q1411
                    have q1659 := Oom.fuse_pos _ _ _ _ _ _ q1624 rfl rfl rfl false _ q1658 q1426
                    have q1660 := Oom.fuse_right _ _ _ _ _ _ q26 q1344 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                    have q1661 := Oom.fuse_cancel _ _ _ _ _ _ q1660 q1350 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1662 := Oom.fuse_both _ _ _ _ _ _ q1661 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1663 := Oom.fuse_pos _ _ _ _ _ _ q1662 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1659 q1441
                    have q1664 := Oom.fuse_right _ _ _ _ _ _ q26 q1350 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1665 := Oom.fuse_cancel _ _ _ _ _ _ q1664 (Oom.L (2 ^ c.h) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1666 := Oom.fuse_both _ _ _ _ _ _ q1665 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                    have q1667 := Oom.fuse_pos _ _ _ _ _ _ q1666 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1663 q1581
                    let q1668 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1543 (Oom.dot (Int.negSucc 0) q1350 (Oom.dot (Int.negSucc 9999) q20 Oom.dotZ)))
                    have q1669 := Oom.FM.Forward.constImp (Oom.Miss false q1668) _ q1667
                    have q1670 := Oom.fuse_pos _ _ _ _ _ _ q506 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q78
                    have q1671 := Oom.fuse_pos _ _ _ _ _ _ q508 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1670 q121
                    have q1672 := Oom.fuse_pos _ _ _ _ _ _ q510 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1671 q136
                    have q1673 := Oom.fuse_pos _ _ _ _ _ _ q512 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1672 q151
                    have q1674 := Oom.fuse_pos _ _ _ _ _ _ q514 rfl rfl rfl false _ q1673 q166
                    have q1675 := Oom.fuse_right _ _ _ _ _ _ q26 q20 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                    have q1676 := Oom.fuse_cancel _ _ _ _ _ _ q1675 q525 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1677 := Oom.fuse_both _ _ _ _ _ _ q1676 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                    have q1678 := Oom.fuse_pos _ _ _ _ _ _ q1677 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1674 q1618
                    have q1679 := Oom.FM.Forward.constImp (Oom.Miss false q1668) _ q1678
                    have q1680 := Oom.FM.Forward.lift3 _ _ _ _ q1566 q1620 q1669 q1679
                    have q1681 := Oom.fuse_pos _ _ _ _ _ _ q1560 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1680)
                    have q1682 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                    have q1683 := Oom.fuse_right _ _ _ _ _ _ q407 q49 (Int.ofNat 4) (Int.negSucc 0) rfl
                    have q1684 := Oom.fuse_left _ _ _ _ _ _ q1683 (Oom.L c.s) (Int.ofNat 4) (Int.ofNat 1) rfl
                    have q1685 := Oom.fuse_cancel _ _ _ _ _ _ q1684 q1542 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1686 := Oom.fuse_both _ _ _ _ _ _ q1685 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1687 := Oom.fuse_right _ _ _ _ _ _ q19 q49 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1688 := Oom.fuse_left _ _ _ _ _ _ q1687 (Oom.L q900) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1689 := Oom.fuse_cancel _ _ _ _ _ _ q1688 (Oom.L c.s) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1690 := Oom.fuse_both _ _ _ _ _ _ q1689 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1691 := Oom.fuse_cancel _ _ _ _ _ _ q26 q49 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1692 := Oom.fuse_cancel _ _ _ _ _ _ q1691 (Oom.L q900) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1693 := Oom.fuse_both _ _ _ _ _ _ q1692 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1694 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q900) (Oom.dot (Int.ofNat 1) q49 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q900))
                    have q1695 := Oom.fuse_pos _ _ _ _ _ _ q1693 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1694
                    have q1696 := Oom.fuse_neg _ _ _ _ _ _ q1690 rfl rfl rfl false false q1695
                    have q1697 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.s) (Oom.dot (Int.ofNat 1) (Oom.L q900) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                      (s_eq c))) q1696
                    have q1698 := Oom.fuse_cancel _ _ _ _ _ _ q1691 (Oom.L c.s) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1699 := Oom.fuse_both _ _ _ _ _ _ q1698 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1700 := Oom.fuse_pos _ _ _ _ _ _ q1699 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1697)
                    have q1701 := Oom.fuse_neg _ _ _ _ _ _ q1686 rfl rfl rfl false false q1700
                    have q1702 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000) (Int.ofNat 1)
                    have q1703 := Oom.fuse_right _ _ _ _ _ _ q1702 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                    have q1704 := Oom.fuse_cancel _ _ _ _ _ _ q1703 (Oom.V c.R) (Int.negSucc 3999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1705 := Oom.fuse_both _ _ _ _ _ _ q1704 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1706 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000)
                      (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                    have q1707 := Oom.fuse_cancel _ _ _ _ _ _ q1706 (Oom.V c.M) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1708 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                    have q1709 := Oom.fuse_both _ _ _ _ _ _ q1707 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1708
                    have q1710 := Oom.fuse_pos _ _ _ _ _ _ q1709 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q78
                    have q1711 := Oom.fuse_pos _ _ _ _ _ _ q1705 rfl rfl rfl true _ q1710 q121
                    have q1712 := Oom.fuse_right _ _ _ _ _ _ q433 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 3999999999999999999999999999999999999) rfl
                    have q1713 := Oom.fuse_cancel _ _ _ _ _ _ q1712 (Oom.V c.dS) (Int.negSucc 3999999999999999999) (Int.ofNat 1) rfl
                    have q1714 := Oom.fuse_both _ _ _ _ _ _ q1713 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1715 := Oom.fuse_pos _ _ _ _ _ _ q1714 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1711 q136
                    have q1716 := Oom.fuse_right _ _ _ _ _ _ q429 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 3999999999999999999) rfl
                    have q1717 := Oom.fuse_cancel _ _ _ _ _ _ q1716 q49 (Int.negSucc 3) (Int.ofNat 1) rfl
                    have q1718 := Oom.fuse_both _ _ _ _ _ _ q1717 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1719 := Oom.fuse_pos _ _ _ _ _ _ q1718 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1715 q151
                    have q1720 := Oom.fuse_cancel _ _ _ _ _ _ q1447 q1542 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1721 := Oom.fuse_both _ _ _ _ _ _ q1720 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                    have q1722 := Oom.fuse_neg _ _ _ _ _ _ q1721 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1719
                    have q1723 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1542 (Oom.dot (Int.ofNat 4) (Oom.L c.s) Oom.dotZ)))) (Oom.Miss false q1545) _ q1682 q1701 q1722
                    have q1724 := Oom.fuse_pos _ _ _ _ _ _ q1556 rfl rfl rfl true _ q1681 (Oom.FM.Forward.toHolds _ _ q1723)
                    have q1725 := Oom.fuse_neg _ _ _ _ _ _ q1551 rfl rfl rfl false false q1724
                    have q1726 := Oom.fuse_pos _ _ _ _ _ _ q1709 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q78
                    have q1727 := Oom.fuse_pos _ _ _ _ _ _ q1705 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1726 q121
                    have q1728 := Oom.fuse_pos _ _ _ _ _ _ q1714 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1727 q136
                    have q1729 := Oom.fuse_pos _ _ _ _ _ _ q1718 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1728 q151
                    have q1730 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                    have q1731 := Oom.fuse_right _ _ _ _ _ _ q407 q49 (Int.negSucc 3) (Int.ofNat 1) rfl
                    have q1732 := Oom.fuse_left _ _ _ _ _ _ q1731 (Oom.L c.s) (Int.negSucc 3) (Int.negSucc 0) rfl
                    have q1733 := Oom.fuse_cancel _ _ _ _ _ _ q1732 q1542 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1734 := Oom.fuse_both _ _ _ _ _ _ q1733 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1737 := fun (q1735 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.s) (Oom.dot (Int.negSucc 0) (Oom.L q900) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                      (s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q1735)
                    have q1738 := Oom.fuse_right _ _ _ _ _ _ q19 q49 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1739 := Oom.fuse_left _ _ _ _ _ _ q1738 (Oom.L q900) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1740 := Oom.fuse_cancel _ _ _ _ _ _ q1739 (Oom.L c.s) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1741 := Oom.fuse_both _ _ _ _ _ _ q1740 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1742 := Oom.fuse_cancel _ _ _ _ _ _ q26 q49 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1743 := Oom.fuse_cancel _ _ _ _ _ _ q1742 (Oom.L q900) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1744 := Oom.fuse_both _ _ _ _ _ _ q1743 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1745 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q900) (Oom.dot (Int.negSucc 0) q49 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q900))
                    have q1746 := Oom.fuse_pos _ _ _ _ _ _ q1744 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1745
                    have q1747 := Oom.fuse_neg _ _ _ _ _ _ q1741 rfl rfl rfl false false q1746
                    have q1748 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1737 q1747)
                    have q1749 := Oom.fuse_cancel _ _ _ _ _ _ q1742 (Oom.L c.s) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1750 := Oom.fuse_both _ _ _ _ _ _ q1749 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1751 := Oom.fuse_pos _ _ _ _ _ _ q1750 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1748
                    have q1752 := Oom.fuse_neg _ _ _ _ _ _ q1734 rfl rfl rfl false false q1751
                    have q1753 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1542 (Oom.dot (Int.negSucc 3) (Oom.L c.s) Oom.dotZ)))) _ q1730 q1752
                    have q1754 := Oom.fuse_right _ _ _ _ _ _ q26 q49 (Int.negSucc 3) (Int.negSucc 3) rfl
                    have q1755 := Oom.fuse_cancel _ _ _ _ _ _ q1754 q1542 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1756 := Oom.fuse_both _ _ _ _ _ _ q1755 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                    have q1757 := Oom.fuse_pos _ _ _ _ _ _ q1756 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1729 (Oom.FM.Forward.toHolds _ _ q1753)
                    let q1758 := Oom.dot (Int.negSucc 9999) q20 (Oom.dot (Int.ofNat 4) q49 Oom.dotZ)
                    have q1759 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1534 (Oom.dot (Int.negSucc 0) q1350 q1758)))) _ q1757
                    have q1760 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1547 q1725 q1759)
                    have q1761 := Oom.fuse_cancel _ _ _ _ _ _ q1456 q1350 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1762 := Oom.fuse_cancel _ _ _ _ _ _ q1761 q1534 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1763 := Oom.fuse_both _ _ _ _ _ _ q1762 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1764 := Oom.fuse_pos _ _ _ _ _ _ q1763 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1760
                    have q1765 := Oom.fuse_neg _ _ _ _ _ _ q1540 rfl rfl rfl false false q1764
                    have q1766 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1536 q1765)
                    have q1767 := Oom.fuse_pos _ _ _ _ _ _ q1514 rfl rfl rfl true _ q1532 q1766
                    have q1768 := Oom.fuse_neg _ _ _ _ _ _ q1509 rfl rfl rfl false false q1767
                    have q1769 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                    have q1770 := Oom.fuse_cancel _ _ _ _ _ _ q1769 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                      (@Eq.refl ℤ (Int.ofNat 0))
                    have q1771 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                    have q1772 := Oom.fuse_both _ _ _ _ _ _ q1770 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1771
                    have q1773 := Oom.fuse_pos _ _ _ _ _ _ q1772 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q78
                    have q1774 := Oom.fuse_right _ _ _ _ _ _ q1639 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999)
                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                    have q1775 := Oom.fuse_cancel _ _ _ _ _ _ q1774 (Oom.V c.R) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1776 := Oom.fuse_both _ _ _ _ _ _ q1775 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1777 := Oom.fuse_pos _ _ _ _ _ _ q1776 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1773 q121
                    have q1778 := Oom.fuse_right _ _ _ _ _ _ q1634 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                    have q1779 := Oom.fuse_cancel _ _ _ _ _ _ q1778 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1780 := Oom.fuse_both _ _ _ _ _ _ q1779 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1781 := Oom.fuse_pos _ _ _ _ _ _ q1780 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1777 q136
                    have q1782 := Oom.fuse_right _ _ _ _ _ _ q1629 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                    have q1783 := Oom.fuse_cancel _ _ _ _ _ _ q1782 q49 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1784 := Oom.fuse_both _ _ _ _ _ _ q1783 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1785 := Oom.fuse_pos _ _ _ _ _ _ q1784 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1781 q151
                    have q1786 := Oom.fuse_right _ _ _ _ _ _ q1625 q49 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                    have q1787 := Oom.fuse_cancel _ _ _ _ _ _ q1786 q20 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1788 := Oom.fuse_both _ _ _ _ _ _ q1787 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1789 := Oom.fuse_pos _ _ _ _ _ _ q1788 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1785 q166
                    have q1790 := Oom.fuse_right _ _ _ _ _ _ q1621 q20 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                    have q1791 := Oom.fuse_cancel _ _ _ _ _ _ q1790 q1347 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                    have q1792 := Oom.fuse_both _ _ _ _ _ _ q1791 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1793 := Oom.fuse_pos _ _ _ _ _ _ q1792 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1789 q1411
                    have q1794 := Oom.fuse_right _ _ _ _ _ _ q26 q1347 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                    have q1795 := Oom.fuse_cancel _ _ _ _ _ _ q1794 q1344 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1796 := Oom.fuse_both _ _ _ _ _ _ q1795 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1797 := Oom.fuse_pos _ _ _ _ _ _ q1796 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1793 q1426
                    have q1798 := Oom.fuse_right _ _ _ _ _ _ q26 q1344 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1799 := Oom.fuse_cancel _ _ _ _ _ _ q1798 (Oom.L c.T) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1800 := Oom.fuse_both _ _ _ _ _ _ q1799 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                    have q1801 := Oom.fuse_pos _ _ _ _ _ _ q1800 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1797 q1529
                    let q1802 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1491 (Oom.dot (Int.negSucc 0) q1350 (Oom.dot (Int.negSucc 0) q1344 q1758)))
                    have q1803 := Oom.FM.Forward.constImp (Oom.Miss false q1802) _ q1801
                    have q1804 := Oom.fuse_right _ _ _ _ _ _ q1345 q20 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                    have q1805 := Oom.fuse_right _ _ _ _ _ _ q1804 q1350 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1806 := Oom.fuse_cancel _ _ _ _ _ _ q1805 q1500 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1807 := Oom.fuse_both _ _ _ _ _ _ q1806 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1808 := Oom.fuse_left _ _ _ _ _ _ q1354 q20 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                    have q1809 := Oom.fuse_right _ _ _ _ _ _ q1808 q1344 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                    have q1810 := Oom.fuse_cancel _ _ _ _ _ _ q1809 q1350 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1811 := Oom.fuse_both _ _ _ _ _ _ q1810 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1812 := Oom.fuse_left _ _ _ _ _ _ q1621 q49 (Int.ofNat 4) (Int.ofNat 4) rfl
                    have q1813 := Oom.fuse_left _ _ _ _ _ _ q1812 q20 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                    have q1814 := Oom.fuse_right _ _ _ _ _ _ q1813 q1347 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                    have q1815 := Oom.fuse_cancel _ _ _ _ _ _ q1814 q1344 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                    have q1816 := Oom.fuse_both _ _ _ _ _ _ q1815 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                    have q1817 := Oom.fuse_left _ _ _ _ _ _ q1625 q49 (Int.ofNat 4) (Int.ofNat 4) rfl
                    have q1818 := Oom.fuse_both _ _ _ _ _ _ q1817 q20 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                    have q1819 := Oom.fuse_cancel _ _ _ _ _ _ q1818 q1347 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1820 := Oom.fuse_both _ _ _ _ _ _ q1819 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1821 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                    have q1822 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995)
                    have q1823 := Oom.fuse_both _ _ _ _ _ _ q1821 q49 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) q1822
                    have q1824 := Oom.fuse_cancel _ _ _ _ _ _ q1823 q20 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1825 := Oom.fuse_both _ _ _ _ _ _ q1824 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1826 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                    have q1827 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999)
                    have q1828 := Oom.fuse_right _ _ _ _ _ _ q1826 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999) q1827
                    have q1829 := Oom.fuse_cancel _ _ _ _ _ _ q1828 q49 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1830 := Oom.fuse_both _ _ _ _ _ _ q1829 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1831 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000) (Int.ofNat 1)
                    have q1832 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999)
                    have q1833 := Oom.fuse_right _ _ _ _ _ _ q1831 (Oom.V c.R) (Int.negSucc 999999999999999999)
                      (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) q1832
                    have q1834 := Oom.fuse_cancel _ _ _ _ _ _ q1833 (Oom.V c.dS) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1835 := Oom.fuse_both _ _ _ _ _ _ q1834 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1836 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000) (Int.ofNat 1)
                    have q1837 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                    have q1838 := Oom.fuse_right _ _ _ _ _ _ q1836 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999)
                      (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q1837
                    have q1839 := Oom.fuse_cancel _ _ _ _ _ _ q1838 (Oom.V c.R) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                      (Int.ofNat 0))
                    have q1840 := Oom.fuse_both _ _ _ _ _ _ q1839 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1841 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                      (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                    have q1842 := Oom.fuse_cancel _ _ _ _ _ _ q1841 (Oom.V c.M) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                      (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1843 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                    have q1844 := Oom.fuse_both _ _ _ _ _ _ q1842 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1843
                    have q1845 := Oom.fuse_pos _ _ _ _ _ _ q1844 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q78
                    have q1846 := Oom.fuse_pos _ _ _ _ _ _ q1840 rfl rfl rfl false _ q1845 q121
                    have q1847 := Oom.fuse_pos _ _ _ _ _ _ q1835 rfl rfl rfl false _ q1846 q136
                    have q1848 := Oom.fuse_pos _ _ _ _ _ _ q1830 rfl rfl rfl false _ q1847 q151
                    have q1849 := Oom.fuse_pos _ _ _ _ _ _ q1825 rfl rfl rfl false _ q1848 q166
                    have q1850 := Oom.fuse_pos _ _ _ _ _ _ q1820 rfl rfl rfl false _ q1849 q1411
                    have q1851 := Oom.fuse_pos _ _ _ _ _ _ q1816 rfl rfl rfl false _ q1850 q1426
                    have q1852 := Oom.fuse_pos _ _ _ _ _ _ q1811 rfl rfl rfl false _ q1851 q1441
                    have q1853 := Oom.fuse_pos _ _ _ _ _ _ q1807 rfl rfl rfl false _ q1852 q1766
                    have q1854 := Oom.FM.Forward.constImp (Oom.Miss false q1802) _ q1853
                    have q1855 := Oom.FM.Forward.lift3 _ _ _ _ q1504 q1768 q1803 q1854
                    have q1856 := Oom.fuse_cancel _ _ _ _ _ _ q1487 q1491 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1857 := Oom.fuse_both _ _ _ _ _ _ q1856 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1858 := Oom.fuse_pos _ _ _ _ _ _ q1857 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1855)
                    have q1859 := Oom.fuse_neg _ _ _ _ _ _ q1498 rfl rfl rfl false false q1858
                    have q1860 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1493 q1859)
                    have q1861 := Oom.fuse_pos _ _ _ _ _ _ q1489 rfl rfl rfl true _ Oom.miss_zero q1860
                    have q1862 := Oom.fuse_right _ _ _ _ _ _ q19 q1347 (Int.ofNat 10) (Int.negSucc 9) rfl
                    let q1863 := Oom.L (2 ^ c.dH)
                    have q1864 := Oom.fuse_left _ _ _ _ _ _ q1862 q1863 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1865 := Oom.fuse_cancel _ _ _ _ _ _ q1864 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1866 := Oom.fuse_both _ _ _ _ _ _ q1865 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1867 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dH :))
                    have q1868 := Oom.fuse_cancel _ _ _ _ _ _ q26 q1347 (Int.negSucc 9) (Int.ofNat 10) rfl
                    have q1869 := Oom.fuse_cancel _ _ _ _ _ _ q1868 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1870 := Oom.fuse_both _ _ _ _ _ _ q1869 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1871 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                    have q1872 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) (Oom.dot (Int.ofNat 10) q1347 Oom.dotZ))) q1871
                    have q1873 := Oom.fuse_pos _ _ _ _ _ _ q1870 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1872
                    have q1874 := Oom.fuse_left _ _ _ _ _ _ q1862 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1875 := Oom.fuse_cancel _ _ _ _ _ _ q1874 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1876 := Oom.fuse_both _ _ _ _ _ _ q1875 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1877 := Oom.fuse_neg _ _ _ _ _ _ q1876 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1873
                    have q1878 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V c.dH) (Oom.dot (Int.ofNat 1) (Oom.V (10 * c.dJ)) Oom.dotZ)))) _ (Oom.Laws.V_le _ _ (Oom.eq_le _ _
                      (dH_eq c))) q1877
                    have q1879 := Oom.fuse_cancel _ _ _ _ _ _ q1868 (Oom.V c.dH) (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1880 := Oom.fuse_both _ _ _ _ _ _ q1879 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1881 := Oom.fuse_pos _ _ _ _ _ _ q1880 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1878)
                    have q1882 := Oom.fuse_left _ _ _ _ _ _ q1862 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1883 := Oom.fuse_cancel _ _ _ _ _ _ q1882 q1863 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1884 := Oom.fuse_both _ _ _ _ _ _ q1883 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1885 := Oom.fuse_neg _ _ _ _ _ _ q1884 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1881
                    have q1886 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1863 (Oom.dot (Int.ofNat 1) (Oom.V c.dH) Oom.dotZ)))) _ q1867 q1885
                    have q1887 := Oom.fuse_cancel _ _ _ _ _ _ q1868 q1863 (Int.ofNat 1) (Int.negSucc 0) rfl
                    have q1888 := Oom.fuse_both _ _ _ _ _ _ q1887 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1889 := Oom.fuse_pos _ _ _ _ _ _ q1888 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1886)
                    have q1890 := Oom.fuse_neg _ _ _ _ _ _ q1866 rfl rfl rfl false false q1889
                    have q1891 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.H) (Oom.dot (Int.ofNat 1) q1863 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (H_eq c))) q1890
                    have q1892 := Oom.fuse_pos _ _ _ _ _ _ q1485 rfl rfl rfl true _ q1861 (Oom.FM.Forward.toHolds _ _ q1891)
                    have q1893 := Oom.fuse_neg _ _ _ _ _ _ q1477 rfl rfl rfl false false q1892
                    have q1894 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
                    have q1895 := Oom.fuse_right _ _ _ _ _ _ q1894 q20 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999) rfl
                    have q1896 := Oom.fuse_cancel _ _ _ _ _ _ q1895 q1347 (Int.negSucc 9) (Int.ofNat 1) rfl
                    have q1897 := Oom.fuse_both _ _ _ _ _ _ q1896 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1898 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000) (Int.ofNat 1)
                    have q1899 := Oom.fuse_right _ _ _ _ _ _ q1898 q49 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999) rfl
                    have q1900 := Oom.fuse_cancel _ _ _ _ _ _ q1899 q20 (Int.negSucc 9999999999999999999) (Int.ofNat 1) rfl
                    have q1901 := Oom.fuse_both _ _ _ _ _ _ q1900 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1902 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000) (Int.ofNat 1)
                    have q1903 := Oom.fuse_right _ _ _ _ _ _ q1902 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999999999999999) rfl
                    have q1904 := Oom.fuse_cancel _ _ _ _ _ _ q1903 q49 (Int.negSucc 9999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1905 := Oom.fuse_both _ _ _ _ _ _ q1904 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1906 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                    have q1907 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999)
                    have q1908 := Oom.fuse_right _ _ _ _ _ _ q1906 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999) q1907
                    have q1909 := Oom.fuse_cancel _ _ _ _ _ _ q1908 (Oom.V c.dS) (Int.negSucc 9999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1910 := Oom.fuse_both _ _ _ _ _ _ q1909 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1911 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                    have q1912 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                    have q1913 := Oom.fuse_right _ _ _ _ _ _ q1911 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999)
                      (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q1912
                    have q1914 := Oom.fuse_cancel _ _ _ _ _ _ q1913 (Oom.V c.R) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1915 := Oom.fuse_both _ _ _ _ _ _ q1914 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                    have q1916 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                      (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                    have q1917 := Oom.fuse_cancel _ _ _ _ _ _ q1916 (Oom.V c.M) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                      (Int.ofNat 0))
                    have q1918 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                    have q1919 := Oom.fuse_both _ _ _ _ _ _ q1917 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1918
                    have q1920 := Oom.fuse_pos _ _ _ _ _ _ q1919 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q78
                    have q1921 := Oom.fuse_pos _ _ _ _ _ _ q1915 rfl rfl rfl false _ q1920 q121
                    have q1922 := Oom.fuse_pos _ _ _ _ _ _ q1910 rfl rfl rfl false _ q1921 q136
                    have q1923 := Oom.fuse_pos _ _ _ _ _ _ q1905 rfl rfl rfl false _ q1922 q151
                    have q1924 := Oom.fuse_pos _ _ _ _ _ _ q1901 rfl rfl rfl false _ q1923 q166
                    have q1925 := Oom.fuse_pos _ _ _ _ _ _ q1897 rfl rfl rfl false _ q1924 q1411
                    have q1928 := fun (q1926 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) q1863 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (H_eq c)))
                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1863 _ _ _ rfl) q1926)
                    have q1929 := Oom.fuse_right _ _ _ _ _ _ q19 q1347 (Int.negSucc 9) (Int.ofNat 10) rfl
                    have q1930 := Oom.fuse_left _ _ _ _ _ _ q1929 q1863 (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1931 := Oom.fuse_cancel _ _ _ _ _ _ q1930 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1932 := Oom.fuse_both _ _ _ _ _ _ q1931 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1933 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH :))
                    have q1936 := fun (q1934 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dH) (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                      (dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q1934)
                    have q1937 := Oom.fuse_cancel _ _ _ _ _ _ q26 q1347 (Int.ofNat 10) (Int.negSucc 9) rfl
                    have q1938 := Oom.fuse_cancel _ _ _ _ _ _ q1937 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1939 := Oom.fuse_both _ _ _ _ _ _ q1938 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1940 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                    have q1941 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (10 * c.dJ)) (Oom.dot (Int.negSucc 9) q1347 Oom.dotZ))) q1940
                    have q1942 := Oom.fuse_pos _ _ _ _ _ _ q1939 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1941
                    have q1943 := Oom.fuse_left _ _ _ _ _ _ q1929 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1944 := Oom.fuse_cancel _ _ _ _ _ _ q1943 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1945 := Oom.fuse_both _ _ _ _ _ _ q1944 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1946 := Oom.fuse_neg _ _ _ _ _ _ q1945 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1942
                    have q1947 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1936 q1946)
                    have q1948 := Oom.fuse_cancel _ _ _ _ _ _ q1937 (Oom.V c.dH) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1949 := Oom.fuse_both _ _ _ _ _ _ q1948 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1950 := Oom.fuse_pos _ _ _ _ _ _ q1949 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1947
                    have q1951 := Oom.fuse_left _ _ _ _ _ _ q1929 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                    have q1952 := Oom.fuse_cancel _ _ _ _ _ _ q1951 q1863 (Int.ofNat 1) (Int.ofNat 1) rfl
                    have q1953 := Oom.fuse_both _ _ _ _ _ _ q1952 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                    have q1954 := Oom.fuse_neg _ _ _ _ _ _ q1953 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1950
                    have q1955 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1863 (Oom.dot (Int.negSucc 0) (Oom.V c.dH) Oom.dotZ)))) _ q1933 q1954
                    have q1956 := Oom.fuse_cancel _ _ _ _ _ _ q1937 q1863 (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1957 := Oom.fuse_both _ _ _ _ _ _ q1956 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                    have q1958 := Oom.fuse_pos _ _ _ _ _ _ q1957 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1955)
                    have q1959 := Oom.fuse_neg _ _ _ _ _ _ q1932 rfl rfl rfl false false q1958
                    have q1960 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1928 q1959)
                    have q1961 := Oom.fuse_right _ _ _ _ _ _ q26 q1347 (Int.negSucc 9) (Int.negSucc 9) rfl
                    have q1962 := Oom.fuse_cancel _ _ _ _ _ _ q1961 (Oom.L c.H) (Int.negSucc 0) (Int.ofNat 1) rfl
                    have q1963 := Oom.fuse_both _ _ _ _ _ _ q1962 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                    have q1964 := Oom.fuse_pos _ _ _ _ _ _ q1963 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1925 q1960
                    have q1965 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1444 (Oom.dot (Int.negSucc 0) q1350 (Oom.dot (Int.negSucc 0) q1344 (Oom.dot
                      (Int.ofNat 10) q1347 q1758)))))) _ q1964
                    have q1966 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1473 q1893 q1965)
                    have q1967 := Oom.fuse_pos _ _ _ _ _ _ q1461 rfl rfl rfl true _ Oom.miss_zero q1966
                    have q1968 := Oom.fuse_neg _ _ _ _ _ _ q1454 rfl rfl rfl true true q1967
                    have q1972 := fun (q1 : Nat.lt (c.E / c.H) q16) => have q1446 := (fun (q1443 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q18 (Oom.dot (Int.negSucc 0) q1444 Oom.dotZ)))) => And.left
                      (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1444 q18 _ _ rfl) q1443) :); have q1969 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1446 q1968) :);
                      have q1970 := (Oom.fuse_pos _ _ _ _ _ _ q1353 rfl rfl rfl false _ q1442 q1969 :);
                      (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q18 (Oom.dot (Int.ofNat 1) q22 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q18
                         (Oom.dot (Int.ofNat 1) q1257 Oom.dotZ)))) _ q17 q1255 q1343 q1970 :)
                    exact Nat.le_of_not_gt q1972)

/-- Checks-and-guesses representation of the local computation. -/
structure Engine (f : c.Fast) where
  k : ℕ
  size : k ≤ c.fastCost
  judge : ((Bits f.b × (Batch c → c.Input)) × Bits k) → SignType
  gates : Gates judge c.fastCost
  valid s : f.localSum s = ∑ w, (judge (s, w) : ℚ)


lemma engine (f : c.Fast) : Nonempty (Engine f) := by
  obtain ⟨k, h, judge, hg, hv⟩ := f.cheap
  exact ⟨⟨k, h, judge, hg, hv⟩⟩

variable {f : c.Fast} (e : Engine f)

/-- Fallback instance. -/
def rest (f : c.Fast) : c.FastInst f.b :=
  ⟨default, default, fun _ _ => ⟨0, by (set_option backward.isDefEq.respectTransparency false in
                                        have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                        have q6 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L c.T) (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q7 := Oom.fuse_cancel _ _ _ _ _ _ q6 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q8 := Oom.fuse_both _ _ _ _ _ _ q7 Oom.dotU (Int.ofNat 0)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                        have q11 := fun (q9 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.T) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                          (Oom.eq_le _ _ (Oom.eq_bwd _ _ (T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q9)
                                        have q12 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                                        let q14 := Oom.V (shield 1000000000000000000 * c.dJ)
                                        have q16 := fun (q13 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dT) (Oom.dot (Int.negSucc 0) q14 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dT_lower c)
                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q14 _ _ _ rfl) q13)
                                        have q17 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                        have q18 := Oom.fuse_left _ _ _ _ _ _ q17 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                        have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q14 (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q20 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                        have q21 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q20
                                        let q23 := Oom.V (shield 1000000000000000000 * c.dp)
                                        have q25 := fun (q22 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) q23 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dJ_lower c)
                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q23 _ _ _ rfl) q22)
                                        let q27 := Oom.V (shield 1000000000000000000 * c.S)
                                        have q29 := fun (q26 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dp) (Oom.dot (Int.negSucc 0) q27 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dp_lower c)
                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q27 _ _ _ rfl) q26)
                                        let q31 := Oom.V (shield 1000000000000000000 * c.dS)
                                        have q33 := fun (q30 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q31 Oom.dotZ)))) => Oom.Laws.V_le _ _ (S_lower c)
                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q31 _ _ _ rfl) q30)
                                        let q35 := Oom.V (shield 1000000000000000000 * c.R)
                                        have q37 := fun (q34 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q35 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dS_lower c)
                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q35 _ _ _ rfl) q34)
                                        let q39 := Oom.V (shield 1000000000000000000 * c.R0)
                                        have q41 := fun (q38 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q39 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R_lower c)
                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q39 _ _ _ rfl) q38)
                                        have q42 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                        have q43 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                        let q46 := Oom.V (shield 1000000000000000000 * c.M)
                                        have q48 := fun (q45 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q46 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R0_lower c)
                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q46 _ _ _ rfl) q45)
                                        have q49 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                        have q53 := fun (q51 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                          (M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q51)
                                        have q54 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                        have q55 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q54)
                                        have q56 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                        have q58 := Oom.fuse_pos _ _ _ _ _ _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q55
                                        have q59 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                        have q62 := Oom.fuse_neg _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q58
                                        have q63 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q53 q62)
                                        have q64 := Oom.fuse_pos _ _ _ _ _ _ q50 rfl rfl rfl true _ Oom.miss_zero q63
                                        have q65 := Oom.fuse_left _ _ _ _ _ _ q17 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                        have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 q46 (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q67 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                        have q68 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q67
                                        have q69 := Oom.fuse_neg _ _ _ _ _ _ q68 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q64
                                        have q70 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q46 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q69
                                        have q71 := Oom.fuse_cancel _ _ _ _ _ _ q42 q46 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                        have q73 := Oom.fuse_pos _ _ _ _ _ _ q72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q70)
                                        have q74 := Oom.fuse_left _ _ _ _ _ _ q5 q46 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q67
                                        have q77 := Oom.fuse_neg _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q73
                                        have q78 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q48 q77)
                                        have q79 := Oom.fuse_pos _ _ _ _ _ _ q44 rfl rfl rfl true _ Oom.miss_zero q78
                                        have q80 := Oom.fuse_left _ _ _ _ _ _ q17 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                        have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 q39 (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q82 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                        have q83 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q82
                                        have q84 := Oom.fuse_neg _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q79
                                        have q85 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q39 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q84
                                        have q86 := Oom.fuse_cancel _ _ _ _ _ _ q42 q39 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 0) rfl
                                        have q88 := Oom.fuse_pos _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q85)
                                        have q89 := Oom.fuse_left _ _ _ _ _ _ q5 q39 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q90 := Oom.fuse_cancel _ _ _ _ _ _ q89 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q82
                                        have q92 := Oom.fuse_neg _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q88
                                        have q93 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q41 q92)
                                        have q94 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 0) rfl
                                        have q96 := Oom.fuse_pos _ _ _ _ _ _ q95 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q93
                                        have q97 := Oom.fuse_left _ _ _ _ _ _ q17 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                        have q98 := Oom.fuse_cancel _ _ _ _ _ _ q97 q35 (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q99 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                        have q100 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q99
                                        have q101 := Oom.fuse_neg _ _ _ _ _ _ q100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q96
                                        have q102 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q35 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q101
                                        have q103 := Oom.fuse_cancel _ _ _ _ _ _ q42 q35 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                        have q105 := Oom.fuse_pos _ _ _ _ _ _ q104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q102)
                                        have q106 := Oom.fuse_left _ _ _ _ _ _ q5 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q107 := Oom.fuse_cancel _ _ _ _ _ _ q106 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q99
                                        have q109 := Oom.fuse_neg _ _ _ _ _ _ q108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q105
                                        have q110 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q37 q109)
                                        have q111 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q112 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                        have q113 := Oom.fuse_pos _ _ _ _ _ _ q112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q110
                                        have q114 := Oom.fuse_left _ _ _ _ _ _ q17 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                        have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q116 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                        have q117 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q116
                                        have q118 := Oom.fuse_neg _ _ _ _ _ _ q117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q113
                                        have q119 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q31 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q118
                                        have q120 := Oom.fuse_cancel _ _ _ _ _ _ q42 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q121 := Oom.fuse_both _ _ _ _ _ _ q120 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                        have q122 := Oom.fuse_pos _ _ _ _ _ _ q121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q119)
                                        have q123 := Oom.fuse_left _ _ _ _ _ _ q5 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q116
                                        have q126 := Oom.fuse_neg _ _ _ _ _ _ q125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q122
                                        have q127 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q33 q126)
                                        have q128 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                        have q130 := Oom.fuse_pos _ _ _ _ _ _ q129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q127
                                        have q131 := Oom.fuse_left _ _ _ _ _ _ q17 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                        have q132 := Oom.fuse_cancel _ _ _ _ _ _ q131 q27 (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q133 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                        have q134 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q133
                                        have q135 := Oom.fuse_neg _ _ _ _ _ _ q134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q130
                                        have q136 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q27 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q135
                                        have q137 := Oom.fuse_cancel _ _ _ _ _ _ q42 q27 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                        have q139 := Oom.fuse_pos _ _ _ _ _ _ q138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q136)
                                        have q140 := Oom.fuse_left _ _ _ _ _ _ q5 q27 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q141 := Oom.fuse_cancel _ _ _ _ _ _ q140 (Oom.V c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q142 := Oom.fuse_both _ _ _ _ _ _ q141 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q133
                                        have q143 := Oom.fuse_neg _ _ _ _ _ _ q142 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q139
                                        have q144 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q29 q143)
                                        have q145 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.V c.dp) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                        have q147 := Oom.fuse_pos _ _ _ _ _ _ q146 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q144
                                        have q148 := Oom.fuse_left _ _ _ _ _ _ q17 (Oom.V c.dp) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                        have q149 := Oom.fuse_cancel _ _ _ _ _ _ q148 q23 (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q150 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                        have q151 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.ofNat 0)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q150
                                        have q152 := Oom.fuse_neg _ _ _ _ _ _ q151 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q147
                                        have q153 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q23 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dp) Oom.dotZ)))) _
                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q152
                                        have q154 := Oom.fuse_cancel _ _ _ _ _ _ q42 q23 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                        have q156 := Oom.fuse_pos _ _ _ _ _ _ q155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q153)
                                        have q157 := Oom.fuse_left _ _ _ _ _ _ q5 q23 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q150
                                        have q160 := Oom.fuse_neg _ _ _ _ _ _ q159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q156
                                        have q161 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q25 q160)
                                        have q162 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                        have q164 := Oom.fuse_pos _ _ _ _ _ _ q163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q161
                                        have q165 := Oom.fuse_neg _ _ _ _ _ _ q21 rfl rfl rfl false false q164
                                        have q166 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q14 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _
                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q165
                                        have q167 := Oom.fuse_cancel _ _ _ _ _ _ q42 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                        have q169 := Oom.fuse_pos _ _ _ _ _ _ q168 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q166)
                                        have q170 := Oom.fuse_left _ _ _ _ _ _ q5 q14 (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q171 := Oom.fuse_cancel _ _ _ _ _ _ q170 (Oom.V c.dT) (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.ofNat 0)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q20
                                        have q173 := Oom.fuse_neg _ _ _ _ _ _ q172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q169
                                        have q174 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q16 q173)
                                        have q175 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.V c.dT) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q176 := Oom.fuse_both _ _ _ _ _ _ q175 Oom.dotU
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                        have q177 := Oom.fuse_pos _ _ _ _ _ _ q176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q174
                                        have q178 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V c.dT) (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q179 := Oom.fuse_cancel _ _ _ _ _ _ q178 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q180 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.ofNat 0)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                        have q181 := Oom.fuse_neg _ _ _ _ _ _ q180 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q177
                                        have q182 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.negSucc 0) (Oom.V c.dT) Oom.dotZ))) :) _ q12 q181
                                        have q183 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q184 := Oom.fuse_both _ _ _ _ _ _ q183 Oom.dotU
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                        have q185 := Oom.fuse_pos _ _ _ _ _ _ q184 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q182)
                                        have q186 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                        have q187 := Oom.fuse_cancel _ _ _ _ _ _ q186 (Oom.L c.T) (Int.ofNat 1) (Int.ofNat 1) rfl
                                        have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.ofNat 0)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q20
                                        have q189 := Oom.fuse_neg _ _ _ _ _ _ q188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q185
                                        have q190 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q11 q189)
                                        have q191 := Oom.fuse_cancel _ _ _ _ _ _ q42 (Oom.L c.T) (Int.negSucc 0) (Int.ofNat 1) rfl
                                        have q192 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                        have q193 := Oom.fuse_pos _ _ _ _ _ _ q192 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q190
                                        have q194 := Oom.fuse_neg _ _ _ _ _ _ q8 rfl rfl rfl false false q193
                                        have q196 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1)
                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                        have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                        have q198 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                        have q199 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.negSucc 0)
                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q198
                                        have q201 := fun (q1 : Nat.le c.T 0) => have q4 := (fun (q2 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) (Oom.L c.T) Oom.dotZ)))) =>
                                          Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q2) :); have q195 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q4 q194) :);
                                          have q200 := (Oom.fuse_pos _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q195 :); (Oom.Laws.L_zeroRow _ rfl q200 :)
                                        exact Nat.lt_of_not_ge q201)⟩⟩

/-- One lane's sign, given trial guesses (only own guesses needed from local engine). -/
def trial (p : Software c) (x : c.Exterior) (j : c.GraphIndex)
    (d : Base c) (z : c.Scratch) (a : Bits f.a) (w : Bits e.k) (i : Col c) : SignType :=
  let ctrl := control d
  let ok := checkColumn d i (stripeOf p i)
  let opt := f.inst a
  let t := opt.getD (rest f)
  let y := hydrate x z (pullFields d (t.read i))
  if (ok ∧ ctrl.1) ∧ opt.isSome ∧ j = addIndex c ctrl.2 t.exponent then
    e.judge ((t.code i, y), w)
  else 0

/-- Trial guesses. -/
abbrev Witness := Base c × c.Scratch × Bits f.a × (c.Lane → Bits e.k)

/-- Trial value. -/
def runTrial (p : Software c) (x : c.Exterior) (j : c.GraphIndex) (w : Witness e) : ℚ :=
  ∏ l, (trial e p x j w.1 w.2.1 w.2.2.1 (w.2.2.2 l) (laneCode c l) : ℚ)

/-- Product of indicators cuts by the conjunction. -/
lemma prod_guard {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (g : ι → SignType) :
    (∏ i, ((if p i then g i else 0 : SignType) : ℚ)) =
      if ∀ i, p i then ∏ i, (g i : ℚ) else 0 := by
  split
  · rename_i h; simp [h]
  rename_i h
  obtain ⟨i, hi⟩ := not_forall.mp h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [if_neg hi]; simp

lemma trial_total (p : Software c) (x : c.Exterior) :
    (∑ j : c.GraphIndex, 2 ^ j.val * ∑ w, runTrial e p x j w) =
      machine p (weight f.eval x) := by
  have form (d : Base c) (z : c.Scratch) (a : Bits f.a)
      (w : c.Lane → Bits e.k) (j : c.GraphIndex) :
      runTrial e p x j (d, z, a, w) =
        let t := (f.inst a).getD (rest f)
        if runs p d ∧ (f.inst a).isSome ∧
            j = addIndex c (command d).exponent t.exponent then
          ∏ l,
            (e.judge ((t.code (laneCode c l),
              input (command d) x z ∘ t.read (laneCode c l)), w l) : ℚ)
        else 0 := by
    simp only [runTrial, trial]
    rw [prod_guard]
    unfold stripeOf
    simp only [forall_and, forall_const, checkColumn_iff, runs]
    congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Witness, Fintype.sum_prod_type, form]
  unfold machine
  apply Finset.sum_congr rfl
  intro d _
  by_cases ok : runs p d
  case neg => simp [ok]
  rw [if_pos ok]
  simp only [weight, Fast.eval, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro z _
  apply Finset.sum_congr rfl; intro a _
  cases f.inst a with
  | none => simp
  | some t =>
    simp [ok]
    rw [← Finset.mul_sum, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    apply congrArg (_ * ·)
    rw [← (laneCode c).prod_comp (fun i =>
      f.localSum (t.code i, input (command d) x z ∘ t.read i))]
    simp_rw [e.valid]
    rw [Fintype.prod_sum]

end OAI.NumberTheory.HeckeWeil.Flats.Diag
