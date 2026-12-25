-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Stock
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Maps

/-! Running families of validation jobs. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit Classical

variable {c : Scale} {I K : Type}

/-- Reports by base `I`. -/
abbrev Form (c : Scale) (I K : Type) := I → Report c K

variable {Y : Type} [Fintype Y]

/-- Sum lane contributions into reports (mod radix; we'll use with sums fitting). -/
def fill (c : Scale) (f : I × Y → K → ℕ) : Form c I K :=
  fun i k => ⟨(∑ y, f (i, y) k) % rad c, Nat.mod_lt _ (by (set_option backward.isDefEq.respectTransparency false in
                                                           have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                           have q6 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (rad c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q7 := Oom.fuse_cancel _ _ _ _ _ _ q6 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q8 := Oom.fuse_both _ _ _ _ _ _ q7 Oom.dotU (Int.ofNat 0)
                                                             (Int.negSucc 79999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                           let q10 := Oom.L (c.H ^ 8)
                                                           have q12 := fun (q9 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (rad c)) (Oom.dot (Int.negSucc 0) q10 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                             (Oom.eq_le _ (rad c) (@Eq.refl ℕ (c.H ^ 8))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q10 _ _ _ rfl) q9)
                                                           have q13 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.H ^ 8)) _ (@Eq.refl ℕ 8) (@Eq.refl Bool true)
                                                           have q14 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 8)
                                                           have q15 := Oom.fuse_left _ _ _ _ _ _ q14 (Oom.L c.H) (Int.negSucc 7) (Int.negSucc 0) rfl
                                                           have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.ofNat 0)
                                                             (Int.negSucc 79999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                           let q19 := Oom.L (2 ^ c.dH)
                                                           have q21 := fun (q18 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) q19 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                             (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q19 _ _ _ rfl) q18)
                                                           let q23 := Oom.V (10 * c.dJ)
                                                           have q25 := fun (q22 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dH) (Oom.dot (Int.negSucc 0) q23 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                             (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q23 _ _ _ rfl) q22)
                                                           have q26 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                           have q27 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10)
                                                           have q28 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.V c.dJ) (Int.negSucc 9) (Int.negSucc 0) rfl
                                                           have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q23 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0)
                                                             (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                           let q32 := Oom.V (shield 1000000000000000000 * c.dp)
                                                           have q34 := fun (q31 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) q32 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                             (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q32 _ _ _ rfl) q31)
                                                           have q35 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                           have q36 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.V c.dp) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                           have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q38 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                           have q39 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0)
                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q38
                                                           let q41 := Oom.V (shield 1000000000000000000 * c.S)
                                                           have q43 := fun (q40 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dp) (Oom.dot (Int.negSucc 0) q41 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                             (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q41 _ _ _ rfl) q40)
                                                           let q45 := Oom.V (shield 1000000000000000000 * c.dS)
                                                           have q47 := fun (q44 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q45 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                             (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q45 _ _ _ rfl) q44)
                                                           let q49 := Oom.V (shield 1000000000000000000 * c.R)
                                                           have q51 := fun (q48 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q49 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                             (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q49 _ _ _ rfl) q48)
                                                           let q53 := Oom.V (shield 1000000000000000000 * c.R0)
                                                           have q55 := fun (q52 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q53 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                             (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q53 _ _ _ rfl) q52)
                                                           have q56 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                           have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                           let q60 := Oom.V (shield 1000000000000000000 * c.M)
                                                           have q62 := fun (q59 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q60 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                             (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q60 _ _ _ rfl) q59)
                                                           have q63 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                           have q67 := fun (q65 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V
                                                             (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q65)
                                                           have q68 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                           have q69 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q68)
                                                           have q70 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                           have q72 := Oom.fuse_pos _ _ _ _ _ _ q71 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q69
                                                           have q73 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                           have q76 := Oom.fuse_neg _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q72
                                                           have q77 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q67 q76)
                                                           have q78 := Oom.fuse_pos _ _ _ _ _ _ q64 rfl rfl rfl true _ Oom.miss_zero q77
                                                           have q79 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                           have q80 := Oom.fuse_cancel _ _ _ _ _ _ q79 q60 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q81 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                           have q82 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q81
                                                           have q83 := Oom.fuse_neg _ _ _ _ _ _ q82 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q78
                                                           have q84 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q60 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q83
                                                           have q85 := Oom.fuse_cancel _ _ _ _ _ _ q56 q60 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                           have q87 := Oom.fuse_pos _ _ _ _ _ _ q86 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q84)
                                                           have q88 := Oom.fuse_left _ _ _ _ _ _ q5 q60 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q81
                                                           have q91 := Oom.fuse_neg _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q87
                                                           have q92 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q62 q91)
                                                           have q93 := Oom.fuse_pos _ _ _ _ _ _ q58 rfl rfl rfl true _ Oom.miss_zero q92
                                                           have q94 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                           have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 q53 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q96 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                           have q97 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 1000000000000000000000000000000000000) q96
                                                           have q98 := Oom.fuse_neg _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q93
                                                           have q99 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q53 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q98
                                                           have q100 := Oom.fuse_cancel _ _ _ _ _ _ q56 q53 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                           have q102 := Oom.fuse_pos _ _ _ _ _ _ q101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q99)
                                                           have q103 := Oom.fuse_left _ _ _ _ _ _ q5 q53 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q96
                                                           have q106 := Oom.fuse_neg _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q102
                                                           have q107 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q55 q106)
                                                           have q108 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                           have q110 := Oom.fuse_pos _ _ _ _ _ _ q109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q107
                                                           have q111 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                           have q112 := Oom.fuse_cancel _ _ _ _ _ _ q111 q49 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q113 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                           have q114 := Oom.fuse_both _ _ _ _ _ _ q112 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q113
                                                           have q115 := Oom.fuse_neg _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q110
                                                           have q116 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q49 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q115
                                                           have q117 := Oom.fuse_cancel _ _ _ _ _ _ q56 q49 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                           have q119 := Oom.fuse_pos _ _ _ _ _ _ q118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q116)
                                                           have q120 := Oom.fuse_left _ _ _ _ _ _ q5 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q113
                                                           have q123 := Oom.fuse_neg _ _ _ _ _ _ q122 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q119
                                                           have q124 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q51 q123)
                                                           have q125 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q126 := Oom.fuse_both _ _ _ _ _ _ q125 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                           have q127 := Oom.fuse_pos _ _ _ _ _ _ q126 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q124
                                                           have q128 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                           have q129 := Oom.fuse_cancel _ _ _ _ _ _ q128 q45 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q130 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                           have q131 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q130
                                                           have q132 := Oom.fuse_neg _ _ _ _ _ _ q131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q127
                                                           have q133 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q45 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q132
                                                           have q134 := Oom.fuse_cancel _ _ _ _ _ _ q56 q45 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                           have q136 := Oom.fuse_pos _ _ _ _ _ _ q135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q133)
                                                           have q137 := Oom.fuse_left _ _ _ _ _ _ q5 q45 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q130
                                                           have q140 := Oom.fuse_neg _ _ _ _ _ _ q139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q136
                                                           have q141 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q47 q140)
                                                           have q142 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                           have q144 := Oom.fuse_pos _ _ _ _ _ _ q143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q141
                                                           have q145 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                           have q146 := Oom.fuse_cancel _ _ _ _ _ _ q145 q41 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q147 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                           have q148 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0)
                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q147
                                                           have q149 := Oom.fuse_neg _ _ _ _ _ _ q148 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q144
                                                           have q150 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q41 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q149
                                                           have q151 := Oom.fuse_cancel _ _ _ _ _ _ q56 q41 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                           have q153 := Oom.fuse_pos _ _ _ _ _ _ q152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q150)
                                                           have q154 := Oom.fuse_left _ _ _ _ _ _ q5 q41 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 (Oom.V c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0)
                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q147
                                                           have q157 := Oom.fuse_neg _ _ _ _ _ _ q156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q153
                                                           have q158 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q43 q157)
                                                           have q159 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.V c.dp) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                           have q161 := Oom.fuse_pos _ _ _ _ _ _ q160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q158
                                                           have q162 := Oom.fuse_neg _ _ _ _ _ _ q39 rfl rfl rfl false false q161
                                                           have q163 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q32 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dp) Oom.dotZ)))) _
                                                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q162
                                                           have q164 := Oom.fuse_cancel _ _ _ _ _ _ q56 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU
                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                           have q166 := Oom.fuse_pos _ _ _ _ _ _ q165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q163)
                                                           have q167 := Oom.fuse_left _ _ _ _ _ _ q5 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 0)
                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q38
                                                           have q170 := Oom.fuse_neg _ _ _ _ _ _ q169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q166
                                                           have q171 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q34 q170)
                                                           have q172 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU
                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                           have q174 := Oom.fuse_pos _ _ _ _ _ _ q173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q171
                                                           have q175 := Oom.fuse_neg _ _ _ _ _ _ q30 rfl rfl rfl false false q174
                                                           have q176 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q23 (Oom.dot (Int.negSucc 9) (Oom.V c.dJ) Oom.dotZ)))) _ q26 q175
                                                           have q177 := Oom.fuse_cancel _ _ _ _ _ _ q56 q23 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU
                                                             (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                           have q179 := Oom.fuse_pos _ _ _ _ _ _ q178 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q176)
                                                           have q180 := Oom.fuse_left _ _ _ _ _ _ q5 q23 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q182 := @Eq.refl ℤ (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                           have q183 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 0)
                                                             (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q182
                                                           have q184 := Oom.fuse_neg _ _ _ _ _ _ q183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q179
                                                           have q185 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q25 q184)
                                                           have q186 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.V c.dH) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU
                                                             (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                           have q188 := Oom.fuse_pos _ _ _ _ _ _ q187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q185
                                                           have q189 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 0)
                                                             (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                           have q192 := Oom.fuse_neg _ _ _ _ _ _ q191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q188
                                                           have q193 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.negSucc 0) (Oom.V c.dH) Oom.dotZ)))) _
                                                             (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH))) q192
                                                           have q194 := Oom.fuse_cancel _ _ _ _ _ _ q56 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU
                                                             (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                           have q196 := Oom.fuse_pos _ _ _ _ _ _ q195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q193)
                                                           have q197 := Oom.fuse_left _ _ _ _ _ _ q5 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0)
                                                             (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q182
                                                           have q200 := Oom.fuse_neg _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q196
                                                           have q201 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q21 q200)
                                                           have q202 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.L c.H) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU
                                                             (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                           have q204 := Oom.fuse_pos _ _ _ _ _ _ q203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q201
                                                           have q205 := Oom.fuse_neg _ _ _ _ _ _ q17 rfl rfl rfl false false q204
                                                           have q206 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 7) (Oom.L c.H) Oom.dotZ)))) _ q13 q205
                                                           have q207 := Oom.fuse_cancel _ _ _ _ _ _ q56 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU
                                                             (Int.ofNat 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 79999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                           have q209 := Oom.fuse_pos _ _ _ _ _ _ q208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q206)
                                                           have q210 := Oom.fuse_left _ _ _ _ _ _ q5 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 (Oom.L (rad c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q212 := @Eq.refl ℤ (Int.ofNat 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                           have q213 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0)
                                                             (Int.negSucc 79999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q212
                                                           have q214 := Oom.fuse_neg _ _ _ _ _ _ q213 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q209
                                                           have q215 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q12 q214)
                                                           have q216 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.L (rad c)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU
                                                             (Int.ofNat 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 79999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                           have q218 := Oom.fuse_pos _ _ _ _ _ _ q217 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q215
                                                           have q219 := Oom.fuse_neg _ _ _ _ _ _ q8 rfl rfl rfl false false q218
                                                           have q221 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1)
                                                             (Int.ofNat 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                           have q222 := Oom.fuse_cancel _ _ _ _ _ _ q221 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q223 := @Eq.refl ℤ (Int.negSucc 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                           have q224 := Oom.fuse_both _ _ _ _ _ _ q222 Oom.dotU (Int.negSucc 0)
                                                             (Int.negSucc 79999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q223
                                                           have q226 := fun (q1 : Nat.le (rad c) 0) => have q4 := (fun (q2 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) (Oom.L
                                                             (rad c)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q2) :); have q220 := (Oom.FM.Forward.toHolds _ _
                                                             (Oom.FM.Forward.lift1 _ _ q4 q219) :); have q225 := (Oom.fuse_pos _ _ _ _ _ _ q224 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false
                                                             (Int.negSucc 0) rfl) q220 :); (Oom.Laws.L_zeroRow _ rfl q225 :)
                                                           exact Nat.lt_of_not_ge q226))⟩

lemma fill_eq (c : Scale) (f : I × Y → K → ℕ) (i : I) (k : K)
    (h : (∑ y, f (i, y) k) < rad c) :
    (fill c f i k).val = ∑ y, f (i, y) k := Nat.mod_eq_of_lt h

lemma claims_iff (test : I → Y → Mark K) (form : Form c I K)
    (hf : ∀ i k, (form i k).val = ∑ y, (test i y).2 k) (r : Form c I K) :
    (∀ i, Claims (test i) (r i)) ↔ (∀ z : I × Y, (test z.1 z.2).1) ∧ r = form := by
  constructor
  · intro h
    refine ⟨fun z => (h z.1).1 z.2, ?_⟩
    ext i k
    exact ((h i).2 k).trans (hf i k).symm
  · rintro ⟨h, rfl⟩ i
    exact ⟨fun y => h (i, y), hf i⟩

/-- Aggregate across bases. -/
def roll [Fintype I] (r : Form c I K) (k : K) := ∑ i, (r i k).val

lemma roll_eq [Fintype I] (f : I × Y → K → ℕ) (form : Form c I K)
    (hf : ∀ i k, (form i k).val = ∑ y, f (i, y) k) (k) :
    roll form k = ∑ z, f z k := by
  rw [Fintype.sum_prod_type]
  simp only [roll, hf]

lemma roll_bound [Fintype I] (r : Form c I K) (k : K) :
    roll r k ≤ Nat.card I * rad c := by unfold roll; (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1
                                                      let q3 := Oom.L (Nat.card I)
                                                      let q4 := Oom.dot (Int.ofNat 1) q3 Oom.dotZ
                                                      let q5 := Oom.dot (Int.ofNat 0) Oom.dotU q4
                                                      let q7 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3 Oom.dotZ)
                                                      have q10 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                      have q11 := Oom.fuse_cancel _ _ _ _ _ _ q10 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q16 := fun (q2 : Oom.Miss false q5 → False) (q6 : Oom.Miss false q7 → False) => have q14 := (fun (q9 : Oom.Holds false q5) =>
                                                        have q13 := (Oom.fuse_pos _ _ _ _ _ _ q12 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q9 :); (q6 q13 :) :);
                                                        (Oom.pivot _ _ (fun (q8 : Oom.Miss false q5) => q2 q8) q14 :)
                                                      let q18 := peak fun i => (r i k).val
                                                      let q19 := Oom.L (Nat.card I * q18)
                                                      let q20 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 Oom.dotZ)
                                                      let q22 := Oom.dot (Int.ofNat 1) q19 Oom.dotZ
                                                      have q29 := fun (q17 : Oom.Miss false q20 → Oom.Miss false q5 → False) (q21 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q22) → False) (q23 : Oom.Miss false q5) => have q27 := (fun
                                                        (q25 : Oom.Holds false q20) => q21 (@Oom.fuse_pos _ _ _ _ q20 _ (@Oom.fuse_both _ _ _ q22 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q10 q19 _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _
                                                        (Oom.miss_neg false (Int.negSucc 0) rfl) q25) :); (Oom.pivot _ _ (fun (q24 : Oom.Miss false q20) => q17 q24 q23) q27 :)
                                                      have q30 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card I * q18))
                                                      let q32 := Oom.L (∑ i, (r i k).val)
                                                      let q33 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 q22)
                                                      have q38 := Oom.fuse_right _ _ _ _ _ _ q10 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q39 := Oom.fuse_cancel _ _ _ _ _ _ q38 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q44 := fun (q31 : Oom.Miss false q33 → False) (q34 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q32 Oom.dotZ)) → False) (q35 : Oom.Miss false (Oom.dot
                                                        (Int.ofNat 0) Oom.dotU q22)) => have q42 := (fun (q37 : Oom.Holds false q33) => have q41 := (Oom.fuse_pos _ _ _ _ _ _ q40 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                        (@Eq.refl Bool true) false _ q35 q37 :); (q34 q41 :) :); (Oom.pivot _ _ (fun (q36 : Oom.Miss false q33) => q31 q36) q42 :)
                                                      let q48 := Oom.V c.dJ
                                                      let q49 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU (Oom.dot
                                                        (Int.ofNat 1) q48 Oom.dotZ)
                                                      have q54 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 80)
                                                        (Int.ofNat 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 q48 (Int.negSucc 79) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q56 := @Eq.refl ℤ (Int.negSucc 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q57 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.negSucc 0)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q56
                                                      have q61 := fun (q47 : Oom.Miss false q49 → False) (q50 : Oom.Miss false q7 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 79) q48 Oom.dotZ)) → False)
                                                        (q51 : Oom.Miss false q7) => have q59 := (fun (q53 : Oom.Holds false q49) => have q58 := (Oom.fuse_pos _ _ _ _ _ _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                        (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q53 :); (q50 q51 q58 :) :); (Oom.pivot _ _ (fun (q52 : Oom.Miss false q49) => q47 q52) q59 :)
                                                      let q63 := Oom.V (shield 1000000000000000000 * c.dp)
                                                      have q65 := fun (q62 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q48 (Oom.dot (Int.negSucc 0) q63 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q63 q48 _ _ rfl) q62)
                                                      have q66 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                      have q67 := Oom.fuse_left _ _ _ _ _ _ q66 q63 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q68 := Oom.fuse_cancel _ _ _ _ _ _ q67 q48 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q69 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q70 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q69
                                                      have q71 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                      have q72 := Oom.fuse_left _ _ _ _ _ _ q71 (Oom.V c.dp) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 q63 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q69
                                                      let q76 := Oom.V (shield 1000000000000000000 * c.S)
                                                      have q78 := fun (q75 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dp) (Oom.dot (Int.negSucc 0) q76 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                        (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q76 _ _ _ rfl) q75)
                                                      let q80 := Oom.V (shield 1000000000000000000 * c.dS)
                                                      have q82 := fun (q79 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q80 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q80 _ _ _ rfl) q79)
                                                      let q84 := Oom.V (shield 1000000000000000000 * c.R)
                                                      have q86 := fun (q83 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q84 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                        (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q84 _ _ _ rfl) q83)
                                                      let q88 := Oom.V (shield 1000000000000000000 * c.R0)
                                                      have q90 := fun (q87 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q88 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q88 _ _ _ rfl) q87)
                                                      have q91 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      let q94 := Oom.V (shield 1000000000000000000 * c.M)
                                                      have q96 := fun (q93 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q94 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                        (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q94 _ _ _ rfl) q93)
                                                      have q97 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                      have q101 := fun (q99 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                        Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q99)
                                                      have q102 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                      have q103 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q102)
                                                      have q104 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                      have q106 := Oom.fuse_pos _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q103
                                                      have q107 := Oom.fuse_left _ _ _ _ _ _ q66 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q108 := Oom.fuse_cancel _ _ _ _ _ _ q107 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                      have q110 := Oom.fuse_neg _ _ _ _ _ _ q109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q106
                                                      have q111 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q101 q110)
                                                      have q112 := Oom.fuse_pos _ _ _ _ _ _ q98 rfl rfl rfl true _ Oom.miss_zero q111
                                                      have q113 := Oom.fuse_left _ _ _ _ _ _ q71 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q94 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q115 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                      have q116 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q115
                                                      have q117 := Oom.fuse_neg _ _ _ _ _ _ q116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q112
                                                      have q118 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q94 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q117
                                                      have q119 := Oom.fuse_cancel _ _ _ _ _ _ q10 q94 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q121 := Oom.fuse_pos _ _ _ _ _ _ q120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q118)
                                                      have q122 := Oom.fuse_left _ _ _ _ _ _ q66 q94 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q115
                                                      have q125 := Oom.fuse_neg _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q121
                                                      have q126 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q96 q125)
                                                      have q127 := Oom.fuse_pos _ _ _ _ _ _ q92 rfl rfl rfl true _ Oom.miss_zero q126
                                                      have q128 := Oom.fuse_left _ _ _ _ _ _ q71 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q129 := Oom.fuse_cancel _ _ _ _ _ _ q128 q88 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q130 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                      have q131 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000) q130
                                                      have q132 := Oom.fuse_neg _ _ _ _ _ _ q131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q127
                                                      have q133 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q88 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q132
                                                      have q134 := Oom.fuse_cancel _ _ _ _ _ _ q10 q88 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q136 := Oom.fuse_pos _ _ _ _ _ _ q135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q133)
                                                      have q137 := Oom.fuse_left _ _ _ _ _ _ q66 q88 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q130
                                                      have q140 := Oom.fuse_neg _ _ _ _ _ _ q139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q136
                                                      have q141 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q90 q140)
                                                      have q142 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q144 := Oom.fuse_pos _ _ _ _ _ _ q143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q141
                                                      have q145 := Oom.fuse_left _ _ _ _ _ _ q71 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q146 := Oom.fuse_cancel _ _ _ _ _ _ q145 q84 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q147 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q148 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q147
                                                      have q149 := Oom.fuse_neg _ _ _ _ _ _ q148 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q144
                                                      have q150 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q84 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q149
                                                      have q151 := Oom.fuse_cancel _ _ _ _ _ _ q10 q84 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q153 := Oom.fuse_pos _ _ _ _ _ _ q152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q150)
                                                      have q154 := Oom.fuse_left _ _ _ _ _ _ q66 q84 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q147
                                                      have q157 := Oom.fuse_neg _ _ _ _ _ _ q156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q153
                                                      have q158 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q86 q157)
                                                      have q159 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q161 := Oom.fuse_pos _ _ _ _ _ _ q160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q158
                                                      have q162 := Oom.fuse_left _ _ _ _ _ _ q71 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q163 := Oom.fuse_cancel _ _ _ _ _ _ q162 q80 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q164 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q165 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q164
                                                      have q166 := Oom.fuse_neg _ _ _ _ _ _ q165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q161
                                                      have q167 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q80 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q166
                                                      have q168 := Oom.fuse_cancel _ _ _ _ _ _ q10 q80 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q170 := Oom.fuse_pos _ _ _ _ _ _ q169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q167)
                                                      have q171 := Oom.fuse_left _ _ _ _ _ _ q66 q80 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q172 := Oom.fuse_cancel _ _ _ _ _ _ q171 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q164
                                                      have q174 := Oom.fuse_neg _ _ _ _ _ _ q173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q170
                                                      have q175 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q82 q174)
                                                      have q176 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q178 := Oom.fuse_pos _ _ _ _ _ _ q177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q175
                                                      have q179 := Oom.fuse_left _ _ _ _ _ _ q71 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q180 := Oom.fuse_cancel _ _ _ _ _ _ q179 q76 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q181 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q182 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.ofNat 0)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q181
                                                      have q183 := Oom.fuse_neg _ _ _ _ _ _ q182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q178
                                                      have q184 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q76 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q183
                                                      have q185 := Oom.fuse_cancel _ _ _ _ _ _ q10 q76 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q187 := Oom.fuse_pos _ _ _ _ _ _ q186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q184)
                                                      have q188 := Oom.fuse_left _ _ _ _ _ _ q66 q76 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q189 := Oom.fuse_cancel _ _ _ _ _ _ q188 (Oom.V c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q190 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.ofNat 0)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q181
                                                      have q191 := Oom.fuse_neg _ _ _ _ _ _ q190 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q187
                                                      have q192 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q78 q191)
                                                      have q193 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V c.dp) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q195 := Oom.fuse_pos _ _ _ _ _ _ q194 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q192
                                                      have q196 := Oom.fuse_neg _ _ _ _ _ _ q74 rfl rfl rfl false false q195
                                                      have q197 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q63 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dp) Oom.dotZ)))) _
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q196
                                                      have q198 := Oom.fuse_cancel _ _ _ _ _ _ q10 q63 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q200 := Oom.fuse_pos _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q197)
                                                      have q201 := Oom.fuse_neg _ _ _ _ _ _ q70 rfl rfl rfl false false q200
                                                      let q203 := Oom.L (rad c)
                                                      let q204 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q203 (Oom.dot (Int.negSucc 79) q48 Oom.dotZ))
                                                      let q206 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q203 Oom.dotZ)
                                                      have q211 := Oom.fuse_right _ _ _ _ _ _ q10 q48 (Int.negSucc 79) (Int.negSucc 79) rfl
                                                      have q212 := Oom.fuse_cancel _ _ _ _ _ _ q211 q203 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q213 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q215 := Oom.fuse_cancel _ _ _ _ _ _ q10 q48 (Int.ofNat 80) (Int.negSucc 79) rfl
                                                      have q216 := Oom.fuse_cancel _ _ _ _ _ _ q215 q203 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q221 := fun (q202 : Oom.Miss false q204 → False) (q205 : Oom.Miss false q7 → Oom.Miss false q206 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q203
                                                        (Oom.dot (Int.ofNat 80) q48 Oom.dotZ))) → False) (q207 : Oom.Miss false q7) (q208 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 79) q48 Oom.dotZ))) =>
                                                        have q219 := (fun (q210 : Oom.Holds false q204) => have q214 := (Oom.fuse_pos _ _ _ _ _ _ q213 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q208 q210 :);
                                                        have q218 := (Oom.fuse_pos _ _ _ _ _ _ q217 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q210 :); (q205 q207 q214 q218 :) :);
                                                        (Oom.pivot _ _ (fun (q209 : Oom.Miss false q204) => q202 q209) q219 :)
                                                      let q223 := Oom.L (c.H ^ 8)
                                                      let q224 := Oom.dot (Int.negSucc 0) q223 Oom.dotZ
                                                      have q226 := fun (q222 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q203 q224))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ (rad c) (@Eq.refl ℕ (c.H ^ 8)))
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q223 q203 _ q224 rfl) q222)
                                                      have q227 := Oom.fuse_right _ _ _ _ _ _ q66 q48 (Int.negSucc 79) (Int.ofNat 80) rfl
                                                      have q228 := Oom.fuse_left _ _ _ _ _ _ q227 q223 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q229 := Oom.fuse_cancel _ _ _ _ _ _ q228 q203 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q230 := Oom.fuse_both _ _ _ _ _ _ q229 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q231 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.H ^ 8)) _ (@Eq.refl ℕ 8) (@Eq.refl Bool true)
                                                      have q232 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 8)
                                                      have q233 := Oom.fuse_right _ _ _ _ _ _ q232 q48 (Int.negSucc 79) (Int.ofNat 10) rfl
                                                      let q234 := Oom.L c.H
                                                      have q235 := Oom.fuse_left _ _ _ _ _ _ q233 q234 (Int.negSucc 7) (Int.negSucc 0) rfl
                                                      have q236 := Oom.fuse_cancel _ _ _ _ _ _ q235 q223 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      let q239 := Oom.L (2 ^ c.dH)
                                                      have q241 := fun (q238 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q234 (Oom.dot (Int.negSucc 0) q239 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                        (Oom.eq_bwd _ _ (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q239 q234 _ _ rfl) q238)
                                                      have q242 := Oom.fuse_right _ _ _ _ _ _ q66 q48 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q243 := Oom.fuse_left _ _ _ _ _ _ q242 q239 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q244 := Oom.fuse_cancel _ _ _ _ _ _ q243 q234 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      let q247 := Oom.V c.dH
                                                      let q248 := Oom.V (10 * c.dJ)
                                                      have q250 := fun (q246 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q247 (Oom.dot (Int.negSucc 0) q248 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _
                                                        (Oom.eq_bwd _ _ (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q248 q247 _ _ rfl) q246)
                                                      have q251 := Oom.fuse_cancel _ _ _ _ _ _ q10 q48 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      have q252 := Oom.fuse_cancel _ _ _ _ _ _ q251 q248 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q253 := Oom.fuse_both _ _ _ _ _ _ q252 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q254 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                      have q255 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q248 (Oom.dot (Int.negSucc 9) q48 Oom.dotZ))) q254
                                                      have q256 := Oom.fuse_pos _ _ _ _ _ _ q253 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q255
                                                      have q257 := Oom.fuse_left _ _ _ _ _ _ q242 q248 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q258 := Oom.fuse_cancel _ _ _ _ _ _ q257 q247 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q259 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q260 := Oom.fuse_neg _ _ _ _ _ _ q259 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q256
                                                      have q261 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q250 q260)
                                                      have q262 := Oom.fuse_cancel _ _ _ _ _ _ q251 q247 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q264 := Oom.fuse_pos _ _ _ _ _ _ q263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q261
                                                      have q265 := Oom.fuse_left _ _ _ _ _ _ q242 q247 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q266 := Oom.fuse_cancel _ _ _ _ _ _ q265 q239 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q267 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q268 := Oom.fuse_neg _ _ _ _ _ _ q267 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q264
                                                      have q269 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q239 (Oom.dot (Int.negSucc 0) q247 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _
                                                        (@Eq.refl ℕ (2 ^ c.dH))) q268
                                                      have q270 := Oom.fuse_cancel _ _ _ _ _ _ q251 q239 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q272 := Oom.fuse_pos _ _ _ _ _ _ q271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q269)
                                                      have q273 := Oom.fuse_neg _ _ _ _ _ _ q245 rfl rfl rfl false false q272
                                                      have q274 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q241 q273)
                                                      have q275 := Oom.fuse_cancel _ _ _ _ _ _ q251 q234 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q277 := Oom.fuse_pos _ _ _ _ _ _ q276 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q274
                                                      have q278 := Oom.fuse_neg _ _ _ _ _ _ q237 rfl rfl rfl false false q277
                                                      have q279 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q223 (Oom.dot (Int.negSucc 7) q234 Oom.dotZ)))) _ q231 q278
                                                      have q280 := Oom.fuse_cancel _ _ _ _ _ _ q215 q223 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q281 := Oom.fuse_both _ _ _ _ _ _ q280 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q282 := Oom.fuse_pos _ _ _ _ _ _ q281 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q279)
                                                      have q283 := Oom.fuse_neg _ _ _ _ _ _ q230 rfl rfl rfl false false q282
                                                      let q285 := Oom.L (Nat.card I * rad c)
                                                      let q286 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q285 (Oom.dot (Int.negSucc 0) q203 (Oom.dot (Int.negSucc 0) q3 Oom.dotZ)))
                                                      let q288 := Oom.dot (Int.ofNat 80) q48 q4
                                                      have q295 := Oom.fuse_cancel _ _ _ _ _ _ q10 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q296 := Oom.fuse_left _ _ _ _ _ _ q295 q48 (Int.ofNat 80) (Int.ofNat 80) rfl
                                                      have q297 := Oom.fuse_right _ _ _ _ _ _ q296 q203 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q298 := Oom.fuse_cancel _ _ _ _ _ _ q297 q285 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q302 := fun (q284 : Oom.Miss false q286 → Oom.Miss false q7 → Oom.Miss false q206 → False) (q287 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                        (Int.negSucc 0) q285 q288)) → False) (q289 : Oom.Miss false q7) (q290 : Oom.Miss false q206) (q291 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q203
                                                        (Oom.dot (Int.ofNat 80) q48 Oom.dotZ)))) => have q293 := (fun (q292 : Oom.Miss false q286) => q284 q292 q289 q290 :); have q301 := (fun (q294 : Oom.Holds false q286) =>
                                                        have q300 := (Oom.fuse_pos _ _ _ _ _ _ q299 rfl rfl rfl true _ q291 q294 :); (q287 q300 :) :); (Oom.pivot _ _ q293 q301 :)
                                                      have q307 := fun (q303 : Oom.Miss false q286) (q304 : Oom.Miss false q7) (q305 : Oom.Miss false q206) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                        (@Oom.Order.ins _ q285 _ _ _ (@Oom.Order.step _ _ q3 q203 _ _ rfl) rfl) q303) q304 q305
                                                      let q309 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 q288)
                                                      have q314 := Oom.fuse_right _ _ _ _ _ _ q10 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q315 := Oom.fuse_right _ _ _ _ _ _ q314 q48 (Int.ofNat 80) (Int.ofNat 80) rfl
                                                      have q316 := Oom.fuse_left _ _ _ _ _ _ q315 q285 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q322 := fun (q308 : Oom.Miss false q309 → False) (q310 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q32 (Oom.dot (Int.negSucc 0) q285 Oom.dotZ))) → False)
                                                        (q311 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q285 q288))) => have q320 := (fun (q313 : Oom.Holds false q309) =>
                                                        have q319 := (Oom.fuse_pos _ _ _ _ _ _ q318 rfl rfl rfl true _ q311 q313 :); (q310 q319 :) :); (Oom.pivot _ _ (fun (q312 : Oom.Miss false q309) => q308 q312) q320 :)
                                                      have q323 := Oom.fuse_right _ _ _ _ _ _ q66 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q324 := Oom.fuse_right _ _ _ _ _ _ q323 q48 (Int.ofNat 80) (Int.negSucc 79) rfl
                                                      have q325 := Oom.fuse_left _ _ _ _ _ _ q324 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q326 := Oom.fuse_cancel _ _ _ _ _ _ q325 q32 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q327 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      let q329 := Oom.L q18
                                                      have q332 := fun (q328 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) q329 q4)))) (q330 : Oom.Miss false q20) => And.left q30
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q19 _ _ _ (@Oom.Order.step _ _ q3 q329 _ q4 rfl) rfl) q328) q330
                                                      have q333 := Oom.fuse_cancel _ _ _ _ _ _ q66 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q334 := Oom.fuse_right _ _ _ _ _ _ q333 q48 (Int.ofNat 80) (Int.negSucc 79) rfl
                                                      have q335 := Oom.fuse_left _ _ _ _ _ _ q334 q329 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q336 := Oom.fuse_cancel _ _ _ _ _ _ q335 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q337 := Oom.fuse_both _ _ _ _ _ _ q336 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q340 := fun (q338 : I) => Nat.le_trans (Nat.le_of_lt (@Oom.fin_lt (rad c) (r q338 k))) (Nat.le_refl (rad c))
                                                      have q341 := Oom.fuse_right _ _ _ _ _ _ q66 q48 (Int.ofNat 80) (Int.negSucc 79) rfl
                                                      have q342 := Oom.fuse_left _ _ _ _ _ _ q341 q203 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q343 := Oom.fuse_cancel _ _ _ _ _ _ q342 q329 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q344 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q345 := Oom.Laws.L_leRow _ _ (Oom.eq_le (rad c) _ (@Eq.refl ℕ (c.H ^ 8)))
                                                      have q346 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.H ^ 8)) _ (@Eq.refl ℕ 8) (@Eq.refl Bool true)
                                                      have q347 := Oom.fuse_right _ _ _ _ _ _ q232 q48 (Int.ofNat 80) (Int.negSucc 9) rfl
                                                      have q348 := Oom.fuse_left _ _ _ _ _ _ q347 q234 (Int.ofNat 8) (Int.ofNat 1) rfl
                                                      have q349 := Oom.fuse_cancel _ _ _ _ _ _ q348 q223 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q350 := Oom.fuse_both _ _ _ _ _ _ q349 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q351 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.H_eq c))
                                                      have q352 := Oom.fuse_right _ _ _ _ _ _ q66 q48 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      have q353 := Oom.fuse_left _ _ _ _ _ _ q352 q239 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q354 := Oom.fuse_cancel _ _ _ _ _ _ q353 q234 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q355 := Oom.fuse_both _ _ _ _ _ _ q354 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q356 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
                                                      have q357 := Oom.fuse_cancel _ _ _ _ _ _ q10 q48 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q358 := Oom.fuse_cancel _ _ _ _ _ _ q357 q248 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q359 := Oom.fuse_both _ _ _ _ _ _ q358 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q360 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                      have q361 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q248 (Oom.dot (Int.ofNat 10) q48 Oom.dotZ))) q360
                                                      have q362 := Oom.fuse_pos _ _ _ _ _ _ q359 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q361
                                                      have q363 := Oom.fuse_left _ _ _ _ _ _ q352 q248 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q364 := Oom.fuse_cancel _ _ _ _ _ _ q363 q247 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q365 := Oom.fuse_both _ _ _ _ _ _ q364 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q366 := Oom.fuse_neg _ _ _ _ _ _ q365 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q362
                                                      have q367 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q247 (Oom.dot (Int.ofNat 1) q248 Oom.dotZ)))) _ q356 q366
                                                      have q368 := Oom.fuse_cancel _ _ _ _ _ _ q357 q247 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q369 := Oom.fuse_both _ _ _ _ _ _ q368 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q370 := Oom.fuse_pos _ _ _ _ _ _ q369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q367)
                                                      have q371 := Oom.fuse_left _ _ _ _ _ _ q352 q247 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q372 := Oom.fuse_cancel _ _ _ _ _ _ q371 q239 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q373 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q374 := Oom.fuse_neg _ _ _ _ _ _ q373 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q370
                                                      have q375 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q239 (Oom.dot (Int.ofNat 1) q247 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _
                                                        (@Eq.refl ℕ (2 ^ c.dH))) q374
                                                      have q376 := Oom.fuse_cancel _ _ _ _ _ _ q357 q239 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q377 := Oom.fuse_both _ _ _ _ _ _ q376 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q378 := Oom.fuse_pos _ _ _ _ _ _ q377 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q375)
                                                      have q379 := Oom.fuse_neg _ _ _ _ _ _ q355 rfl rfl rfl false false q378
                                                      have q380 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q234 (Oom.dot (Int.ofNat 1) q239 Oom.dotZ)))) _ q351 q379
                                                      have q381 := Oom.fuse_cancel _ _ _ _ _ _ q357 q234 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q383 := Oom.fuse_pos _ _ _ _ _ _ q382 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q380)
                                                      have q384 := Oom.fuse_neg _ _ _ _ _ _ q350 rfl rfl rfl false false q383
                                                      have q385 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q223 (Oom.dot (Int.ofNat 8) q234 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                        (Int.negSucc 0) Oom.dotU q224)) _ q346 q384 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q224 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q341 q223 _ _ (@Eq.refl ℤ
                                                        (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q49 _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                        (@Eq.refl Bool true) _ _ (@Oom.miss_neg _ _ (@Eq.refl Bool true)) (@Oom.FM.Forward.toHolds _ q49 (Oom.FM.Forward.lift1 _ _ q65 q201))))
                                                      have q386 := Oom.fuse_cancel _ _ _ _ _ _ q10 q48 (Int.negSucc 79) (Int.ofNat 80) rfl
                                                      have q387 := Oom.fuse_cancel _ _ _ _ _ _ q386 q223 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q388 := Oom.fuse_both _ _ _ _ _ _ q387 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q389 := Oom.fuse_pos _ _ _ _ _ _ q388 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q385)
                                                      have q390 := Oom.fuse_left _ _ _ _ _ _ q341 q223 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q391 := Oom.fuse_cancel _ _ _ _ _ _ q390 q203 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q392 := Oom.fuse_both _ _ _ _ _ _ q391 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q393 := Oom.fuse_neg _ _ _ _ _ _ q392 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q389
                                                      have q394 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q203 (Oom.dot (Int.ofNat 1) q223 Oom.dotZ)))) _ q345 q393
                                                      have q395 := Oom.fuse_cancel _ _ _ _ _ _ q386 q203 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q396 := Oom.fuse_both _ _ _ _ _ _ q395 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q397 := Oom.fuse_pos _ _ _ _ _ _ q396 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q394)
                                                      have q398 := Oom.fuse_neg _ _ _ _ _ _ q344 rfl rfl rfl false false q397
                                                      have q399 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q329 (Oom.dot (Int.ofNat 1) q203 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                        (peak_le q340)) q398
                                                      have q400 := Oom.fuse_cancel _ _ _ _ _ _ q386 q329 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q401 := Oom.fuse_both _ _ _ _ _ _ q400 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q402 := Oom.fuse_pos _ _ _ _ _ _ q401 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q399)
                                                      have q403 := Oom.fuse_neg _ _ _ _ _ _ q337 rfl rfl rfl false false q402
                                                      have q404 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 80) (Int.ofNat 1)
                                                      have q405 := Oom.fuse_left _ _ _ _ _ _ q404 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q406 := Oom.fuse_cancel _ _ _ _ _ _ q405 q48 (Int.negSucc 79) (Int.ofNat 1) rfl
                                                      have q407 := Oom.fuse_both _ _ _ _ _ _ q406 Oom.dotU (Int.negSucc 0)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.negSucc 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                      have q408 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1)
                                                        (Int.ofNat 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q409 := Oom.fuse_cancel _ _ _ _ _ _ q408 q3 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q410 := @Eq.refl ℤ (Int.negSucc 79999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                      have q411 := Oom.fuse_both _ _ _ _ _ _ q409 Oom.dotU
                                                        (Int.negSucc 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (Int.negSucc 0) q410
                                                      have q412 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base (Nat.card I))
                                                      have q413 := Oom.fuse_pos _ _ _ _ _ _ q411 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q412
                                                      have q414 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q65 q201)
                                                      have q415 := Oom.fuse_pos _ _ _ _ _ _ q407 rfl rfl rfl true _ q413 q414
                                                      have q416 := Oom.fuse_cancel _ _ _ _ _ _ q324 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q417 := Oom.fuse_both _ _ _ _ _ _ q416 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q418 := Oom.fuse_neg _ _ _ _ _ _ q417 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q415
                                                      have q419 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q332 q403 q418)
                                                      have q420 := Oom.fuse_cancel _ _ _ _ _ _ q11 q48 (Int.negSucc 79) (Int.ofNat 80) rfl
                                                      have q421 := Oom.fuse_cancel _ _ _ _ _ _ q420 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q422 := Oom.fuse_both _ _ _ _ _ _ q421 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q423 := Oom.fuse_pos _ _ _ _ _ _ q422 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q419
                                                      have q424 := Oom.fuse_neg _ _ _ _ _ _ q327 rfl rfl rfl false false q423
                                                      have q425 := Oom.FM.Forward.lift1 (Oom.Miss false q33) _ (@Oom.Laws.L_leRow _ _ (@Oom.sum_bound I _ _)) q424
                                                      have q432 := fun (q1 : Nat.lt (Nat.card I * rad c) (∑ i, (r i k).val)) => have q45 := (Oom.combine _ _ _ q44 (@Oom.Laws.L_leRow _ _ (@Oom.sum_bound I _ _)) (And.right
                                                        (Oom.Laws.L_ltRow _ _ q1)) :); have q46 := (Oom.combine _ _ _ q29 (And.left (And.right q30)) q45 :); have q428 := (fun (q426 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                        (Int.ofNat 1) q32 (Oom.dot (Int.negSucc 0) q285 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q285 q32 _ _ rfl) q426) :);
                                                        have q429 := (Oom.combine _ _ _ q302 q307 (Oom.combine _ _ _ q322 q425 q428) :); have q430 := (Oom.combine _ _ _ q221 (Oom.FM.Forward.lift1 _ _ q226 q283) q429 :);
                                                        have q431 := (Oom.combine _ _ _ q61 (Oom.FM.Forward.lift1 _ _ q65 q201) q430 :); (Oom.combine _ _ _ q16 q46 q431 :)
                                                      exact Nat.le_of_not_gt q432)

variable {A S : Type} [Fintype S]

lemma inner_gates : Gates (@inner c) (c.h ^ 8) := by
  unfold inner Fin.natAdd
  (suffices q0 : OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : Scale.Inner c) => Scale.extFill c) (span fun (s : Scale.Inner c) =>
     s.2.val)) ≤ c.h ^ OfNat.ofNat (nat_lit 8) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Cost.fst _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Scale.Inner c) instBusProd)
      have q4 := fun (q2 : Scale.Inner c) => @Fin.natAdd._proof_1 (Scale.innerFill c) (Scale.extFill c) q2.2
      have q5 := @Finite.of_fintype (Scale.Page c) (Fin.fintype (Scale.pageCount c))
      have q6 := @Finite.of_fintype (Fin (Scale.innerFill c)) (Fin.fintype (Scale.innerFill c))
      have q7 := @Cost.const (Scale.Inner c) ℕ instBusNat (Deck.own (Scale.Inner c)) (Scale.extFill c)
      have q8 := @Cost.snd _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Scale.Inner c) instBusProd)
      have q9 := @Cost.addNat _ _ _ _ _ _ (@Finite.instProd _ _ q5 q6) q7 (Cost.map q8 (@Gates.fin_val (Scale.innerFill c)))
      exact Cost.le (Cost.pair q1 (Cost.fin q4 q9)) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 := Scale.innerFill c
                                                           let q3 := span fun (s : Fin (Scale.pageCount c) × Fin q2) => s.2.val
                                                           let q4 := max (span fun (s : Fin (Scale.pageCount c) × Fin q2) => Scale.extFill c) q3
                                                           let q5 := 16 * q4
                                                           let q6 := 0 + (0 + 0) + q5
                                                           let q7 := 0 + q6
                                                           have q8 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q7))
                                                           have q9 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                           let q10 := Oom.V c.dS
                                                           have q11 := Oom.fuse_right _ _ _ _ _ _ q9 q10 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                           let q12 := Oom.L q6
                                                           have q13 := Oom.fuse_left _ _ _ _ _ _ q11 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           let q14 := Oom.L q7
                                                           have q15 := Oom.fuse_cancel _ _ _ _ _ _ q13 q14 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) rfl
                                                           have q17 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                           have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q10 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                           have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                                                           have q21 := And.right (And.right (@Oom.Laws.L_add_up _ q5 q6 rfl))
                                                           let q23 := Oom.L q5
                                                           let q24 := Oom.L q4
                                                           have q27 := fun (q22 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q23 (Oom.dot (Int.ofNat 1) q24 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))))
                                                             (q25 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q23 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q5))
                                                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q23 _ _ _ (@Oom.Order.step _ _ _ q24 _ _ rfl) rfl) q22) q25
                                                           have q28 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q29 := Oom.fuse_left _ _ _ _ _ _ q28 q24 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q23 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                                           let q32 := Nat.clog (OfNat.ofNat (nat_lit 2)) (peak fun (s : Fin (Scale.pageCount c) × Fin q2) => Scale.extFill c)
                                                           let q33 := max q32 (Nat.clog 2 1)
                                                           let q34 := q33 + 1
                                                           have q35 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q34))
                                                           have q37 := fun (q36 : Fin (Scale.pageCount c) × Fin q2) => Nat.le_refl (Scale.extFill c)
                                                           have q38 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q37))
                                                           let q40 := Oom.L (Nat.clog 2 c.T * 2)
                                                           let q41 := Oom.L (Nat.clog 2 c.T)
                                                           have q43 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 c.T * 2))
                                                           have q45 := fun (q39 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q40 (Oom.dot (Int.ofNat 1) (Oom.L 2) (Oom.dot (Int.ofNat 1) q41 Oom.dotZ)))))
                                                             (q42 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q40 Oom.dotZ))) => And.left q43 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q40 _ _ _
                                                             (@Oom.Order.step _ _ q41 _ _ _ rfl) rfl) q39) q42
                                                           have q46 := Oom.fuse_left _ _ _ _ _ _ q11 q41 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q47 := Oom.fuse_left _ _ _ _ _ _ q46 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q48 := Oom.fuse_cancel _ _ _ _ _ _ q47 q40 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q50 := Oom.fuse_left _ _ _ _ _ _ q17 q10 (Int.negSucc 3) (Int.negSucc 3) rfl
                                                           have q51 := Oom.fuse_left _ _ _ _ _ _ q50 q41 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q52 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q54 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.T_eq c)))
                                                           have q55 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dT))
                                                           have q56 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dT_eq c))
                                                           have q57 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.S ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                           have q58 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                                                           have q59 := Oom.fuse_right _ _ _ _ _ _ q58 q10 (Int.ofNat 4) (Int.negSucc 0) rfl
                                                           have q60 := Oom.fuse_left _ _ _ _ _ _ q59 (Oom.L c.S) (Int.ofNat 4) (Int.ofNat 1) rfl
                                                           let q61 := Oom.L (c.S ^ 4)
                                                           have q62 := Oom.fuse_cancel _ _ _ _ _ _ q60 q61 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q64 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.S_eq c))
                                                           have q65 := Oom.fuse_right _ _ _ _ _ _ q9 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           let q66 := Oom.L (2 ^ c.dS)
                                                           have q67 := Oom.fuse_left _ _ _ _ _ _ q65 q66 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q68 := Oom.fuse_cancel _ _ _ _ _ _ q67 (Oom.L c.S) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q70 := Oom.fuse_cancel _ _ _ _ _ _ q17 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q71 := Oom.fuse_cancel _ _ _ _ _ _ q70 q66 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q73 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q66 (Oom.dot (Int.ofNat 1) q10 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                                             (2 ^ c.dS)))
                                                           have q74 := Oom.fuse_pos _ _ _ _ _ _ q72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q73
                                                           have q75 := Oom.fuse_neg _ _ _ _ _ _ q69 rfl rfl rfl false false q74
                                                           have q76 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.S) (Oom.dot (Int.ofNat 1) q66 Oom.dotZ)))) _ q64 q75
                                                           have q77 := Oom.fuse_cancel _ _ _ _ _ _ q70 (Oom.L c.S) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q79 := Oom.fuse_pos _ _ _ _ _ _ q78 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q76)
                                                           have q80 := Oom.fuse_neg _ _ _ _ _ _ q63 rfl rfl rfl false false q79
                                                           have q81 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
                                                           let q82 := Oom.V c.R
                                                           have q83 := Oom.fuse_right _ _ _ _ _ _ q81 q82 (Int.negSucc 999999999999999999) (Int.negSucc 3999999999999999999) rfl
                                                           have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 q10 (Int.negSucc 3) (Int.ofNat 1) rfl
                                                           have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           let q87 := Oom.V (shield 1000000000000000000 * c.R0)
                                                           have q89 := fun (q86 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q82 (Oom.dot (Int.negSucc 0) q87 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q87 q82 _ _ rfl) q86)
                                                           have q90 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                           have q91 := Oom.fuse_left _ _ _ _ _ _ q90 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                           have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 q87 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q93 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                           have q94 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 1000000000000000000000000000000000000) q93
                                                           have q95 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                           let q98 := Oom.V (shield 1000000000000000000 * c.M)
                                                           have q100 := fun (q97 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q98 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                             (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q98 _ _ _ rfl) q97)
                                                           have q101 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                           have q105 := fun (q103 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V
                                                             (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q103)
                                                           have q106 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                           have q107 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q106)
                                                           have q108 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                           have q110 := Oom.fuse_pos _ _ _ _ _ _ q109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q107
                                                           have q111 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q112 := Oom.fuse_cancel _ _ _ _ _ _ q111 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q113 := Oom.fuse_both _ _ _ _ _ _ q112 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                           have q114 := Oom.fuse_neg _ _ _ _ _ _ q113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q110
                                                           have q115 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q105 q114)
                                                           have q116 := Oom.fuse_pos _ _ _ _ _ _ q102 rfl rfl rfl true _ Oom.miss_zero q115
                                                           have q117 := Oom.fuse_left _ _ _ _ _ _ q90 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                           have q118 := Oom.fuse_cancel _ _ _ _ _ _ q117 q98 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q119 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                           have q120 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q119
                                                           have q121 := Oom.fuse_neg _ _ _ _ _ _ q120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q116
                                                           have q122 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q98 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q121
                                                           have q123 := Oom.fuse_cancel _ _ _ _ _ _ q17 q98 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                           have q125 := Oom.fuse_pos _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q122)
                                                           have q126 := Oom.fuse_left _ _ _ _ _ _ q9 q98 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q119
                                                           have q129 := Oom.fuse_neg _ _ _ _ _ _ q128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q125
                                                           have q130 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q100 q129)
                                                           have q131 := Oom.fuse_pos _ _ _ _ _ _ q96 rfl rfl rfl true _ Oom.miss_zero q130
                                                           have q132 := Oom.fuse_neg _ _ _ _ _ _ q94 rfl rfl rfl false false q131
                                                           have q133 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q87 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q132
                                                           have q134 := Oom.fuse_cancel _ _ _ _ _ _ q17 q87 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                           have q136 := Oom.fuse_pos _ _ _ _ _ _ q135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q133)
                                                           have q137 := Oom.fuse_left _ _ _ _ _ _ q9 q87 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 q82 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q93
                                                           have q140 := Oom.fuse_neg _ _ _ _ _ _ q139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q136
                                                           have q141 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q89 q140)
                                                           have q142 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000001)
                                                           have q143 := Oom.fuse_cancel _ _ _ _ _ _ q142 q82 (Int.negSucc 3999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q144 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000)
                                                           have q145 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q144
                                                           have q146 := Oom.fuse_pos _ _ _ _ _ _ q145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q141
                                                           let q148 := Oom.V (shield 1000000000000000000 * c.R)
                                                           have q150 := fun (q147 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) q148 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q148 q10 _ _ rfl) q147)
                                                           have q151 := Oom.fuse_right _ _ _ _ _ _ q9 q82 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                           have q152 := Oom.fuse_left _ _ _ _ _ _ q151 q148 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q153 := Oom.fuse_cancel _ _ _ _ _ _ q152 q10 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q155 := Oom.fuse_cancel _ _ _ _ _ _ q17 q82 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                           have q156 := Oom.fuse_cancel _ _ _ _ _ _ q155 q148 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q158 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q148 (Oom.dot (Int.negSucc 999999999999999999) q82 Oom.dotZ)))
                                                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                           have q159 := Oom.fuse_pos _ _ _ _ _ _ q157 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q158
                                                           have q160 := Oom.fuse_neg _ _ _ _ _ _ q154 rfl rfl rfl false false q159
                                                           have q161 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q150 q160)
                                                           have q162 := Oom.fuse_pos _ _ _ _ _ _ q85 rfl rfl rfl true _ q146 q161
                                                           have q163 := Oom.fuse_cancel _ _ _ _ _ _ q11 q61 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q164 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                           have q165 := Oom.fuse_neg _ _ _ _ _ _ q164 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q162
                                                           have q166 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q61 (Oom.dot (Int.ofNat 4) (Oom.L c.S) Oom.dotZ)))) (Oom.Miss false
                                                             (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q61 Oom.dotZ))) _ q57 q80 q165
                                                           have q167 := Oom.fuse_cancel _ _ _ _ _ _ q18 q61 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q169 := Oom.fuse_pos _ _ _ _ _ _ q168 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q166)
                                                           have q170 := Oom.fuse_left _ _ _ _ _ _ q11 q61 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q171 := Oom.fuse_cancel _ _ _ _ _ _ q170 (Oom.L c.dT) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q173 := Oom.fuse_neg _ _ _ _ _ _ q172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q169
                                                           have q174 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dT) (Oom.dot (Int.ofNat 1) q61 Oom.dotZ)))) _ q56 q173
                                                           have q175 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.L c.dT) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q176 := Oom.fuse_both _ _ _ _ _ _ q175 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q177 := Oom.fuse_pos _ _ _ _ _ _ q176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q174)
                                                           have q178 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L c.dT) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           let q179 := Oom.L (Nat.clog 2 (2 ^ c.dT))
                                                           have q180 := Oom.fuse_cancel _ _ _ _ _ _ q178 q179 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q182 := Oom.fuse_neg _ _ _ _ _ _ q181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q177
                                                           have q183 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q179 (Oom.dot (Int.ofNat 1) (Oom.L c.dT) Oom.dotZ)))) _ q55 q182
                                                           have q184 := Oom.fuse_cancel _ _ _ _ _ _ q18 q179 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q185 := Oom.fuse_both _ _ _ _ _ _ q184 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q186 := Oom.fuse_pos _ _ _ _ _ _ q185 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q183)
                                                           have q187 := Oom.fuse_left _ _ _ _ _ _ q11 q179 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q188 := Oom.fuse_cancel _ _ _ _ _ _ q187 q41 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q189 := Oom.fuse_both _ _ _ _ _ _ q188 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q190 := Oom.fuse_neg _ _ _ _ _ _ q189 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q186
                                                           have q191 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q41 (Oom.dot (Int.ofNat 1) q179 Oom.dotZ)))) _ q54 q190
                                                           have q192 := Oom.fuse_cancel _ _ _ _ _ _ q18 q41 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           have q194 := Oom.fuse_pos _ _ _ _ _ _ q193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q191)
                                                           have q195 := Oom.fuse_pos _ _ _ _ _ _ q53 rfl rfl rfl true _ q194 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
                                                           have q196 := Oom.fuse_neg _ _ _ _ _ _ q49 rfl rfl rfl false false q195
                                                           have q197 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                           have q198 := Oom.fuse_right _ _ _ _ _ _ q197 q10 (Int.ofNat 4) (Int.negSucc 1) rfl
                                                           have q199 := Oom.fuse_cancel _ _ _ _ _ _ q198 q40 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q200 := Oom.fuse_both _ _ _ _ _ _ q199 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q201 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
                                                           have q202 := Oom.fuse_right _ _ _ _ _ _ q201 q82 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999) rfl
                                                           have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 q10 (Int.negSucc 1) (Int.ofNat 1) rfl
                                                           have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q205 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000001)
                                                           have q206 := Oom.fuse_cancel _ _ _ _ _ _ q205 q82 (Int.negSucc 1999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q207 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000)
                                                           have q208 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q207
                                                           have q209 := Oom.fuse_pos _ _ _ _ _ _ q208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q141
                                                           have q210 := Oom.fuse_pos _ _ _ _ _ _ q204 rfl rfl rfl true _ q209 q161
                                                           have q211 := Oom.fuse_neg _ _ _ _ _ _ q200 rfl rfl rfl false false q210
                                                           have q212 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q45 q196 q211)
                                                           have q213 := Oom.fuse_cancel _ _ _ _ _ _ q18 q40 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q214 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                           have q215 := Oom.fuse_pos _ _ _ _ _ _ q214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q212
                                                           have q216 := Oom.fuse_left _ _ _ _ _ _ q11 q40 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           let q217 := c.T ^ 2
                                                           let q218 := Oom.L (Nat.clog 2 q217)
                                                           have q219 := Oom.fuse_cancel _ _ _ _ _ _ q216 q218 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q221 := Oom.fuse_neg _ _ _ _ _ _ q220 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q215
                                                           have q222 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q218 (Oom.dot (Int.ofNat 1) q40 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                             (Oom.C.pow c.T 2)) q221
                                                           have q223 := Oom.fuse_cancel _ _ _ _ _ _ q18 q218 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q224 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q225 := Oom.fuse_pos _ _ _ _ _ _ q224 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q222)
                                                           have q226 := Oom.fuse_left _ _ _ _ _ _ q11 q218 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           let q227 := Oom.L (Nat.clog 2 (q217 - q217 / c.r ^ shield 1000))
                                                           have q228 := Oom.fuse_cancel _ _ _ _ _ _ q226 q227 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q230 := Oom.fuse_neg _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q225
                                                           let q231 := Oom.dot (Int.ofNat 1) q218 Oom.dotZ
                                                           have q232 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q227 q231))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.sub _ _)) q230
                                                           have q233 := Oom.fuse_cancel _ _ _ _ _ _ q18 q227 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                           have q235 := Oom.fuse_pos _ _ _ _ _ _ q234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q232)
                                                           have q236 := Oom.fuse_left _ _ _ _ _ _ q11 q227 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           let q237 := Oom.L (Nat.clog 2 (Scale.extFill c))
                                                           have q238 := Oom.fuse_cancel _ _ _ _ _ _ q236 q237 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q239 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q240 := Oom.fuse_neg _ _ _ _ _ _ q239 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q235
                                                           have q241 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q237 (Oom.dot (Int.ofNat 1) q227 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                             (@Oom.Push.cLog _ _ (@Oom.eq_le _ _ rfl))) q240
                                                           have q242 := Oom.fuse_cancel _ _ _ _ _ _ q18 q237 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q243 := Oom.fuse_both _ _ _ _ _ _ q242 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                           have q244 := Oom.fuse_pos _ _ _ _ _ _ q243 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q241)
                                                           have q245 := Oom.fuse_left _ _ _ _ _ _ q11 q237 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           let q246 := Oom.L q32
                                                           have q247 := Oom.fuse_cancel _ _ _ _ _ _ q245 q246 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q249 := Oom.fuse_neg _ _ _ _ _ _ q248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q244
                                                           have q250 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q246 (Oom.dot (Int.ofNat 1) q237 Oom.dotZ)))) _ q38 q249
                                                           have q251 := Oom.fuse_cancel _ _ _ _ _ _ q18 q246 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q253 := Oom.fuse_pos _ _ _ _ _ _ q252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q250)
                                                           have q254 := Oom.fuse_left _ _ _ _ _ _ q11 q246 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           let q255 := Oom.L q33
                                                           have q256 := Oom.fuse_cancel _ _ _ _ _ _ q254 q255 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q258 := Oom.fuse_neg _ _ _ _ _ _ q257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q253
                                                           have q259 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                                           have q260 := Oom.fuse_left _ _ _ _ _ _ q259 q10 (Int.negSucc 3) (Int.negSucc 1) rfl
                                                           have q261 := Oom.fuse_cancel _ _ _ _ _ _ q260 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q263 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                           have q264 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q267 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q268 := Oom.fuse_both _ _ _ _ _ _ q267 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                           have q269 := Oom.fuse_pos _ _ _ _ _ _ q268 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                           have q270 := Oom.fuse_neg _ _ _ _ _ _ q266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q269
                                                           have q271 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _
                                                             (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q263)) q270
                                                           have q272 := Oom.fuse_pos _ _ _ _ _ _ q262 rfl rfl rfl true _ q210 (Oom.FM.Forward.toHolds _ _ q271)
                                                           have q273 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q274 := Oom.fuse_cancel _ _ _ _ _ _ q273 q255 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q275 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q276 := Oom.fuse_neg _ _ _ _ _ _ q275 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q272
                                                           have q277 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q255 (Oom.dot (Int.ofNat 1) q246 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                             (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q255 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q33)) q258 q276
                                                           have q278 := Oom.fuse_cancel _ _ _ _ _ _ q18 q255 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                           have q280 := Oom.fuse_pos _ _ _ _ _ _ q279 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q277)
                                                           have q281 := Oom.fuse_left _ _ _ _ _ _ q11 q255 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           let q282 := Oom.L q34
                                                           have q283 := Oom.fuse_cancel _ _ _ _ _ _ q281 q282 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q285 := Oom.fuse_neg _ _ _ _ _ _ q284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q280
                                                           have q286 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q287 := Oom.fuse_cancel _ _ _ _ _ _ q286 q282 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q289 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q290 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                           have q291 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                                           have q292 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q291
                                                           have q293 := Oom.fuse_pos _ _ _ _ _ _ q290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q162 q292
                                                           have q294 := Oom.fuse_neg _ _ _ _ _ _ q288 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q293
                                                           have q295 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q282 (Oom.dot (Int.ofNat 1) q255 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                             (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q282 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q35 q285 q294
                                                           have q296 := Oom.fuse_cancel _ _ _ _ _ _ q18 q282 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                           have q298 := Oom.fuse_pos _ _ _ _ _ _ q297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q295)
                                                           have q299 := Oom.fuse_left _ _ _ _ _ _ q11 q282 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           let q300 := Oom.L (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : Fin (Scale.pageCount c) × Fin q2) => Scale.extFill c) + OfNat.ofNat (nat_lit 1)))
                                                           have q301 := Oom.fuse_cancel _ _ _ _ _ _ q299 q300 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q302 := Oom.fuse_both _ _ _ _ _ _ q301 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                           have q303 := Oom.fuse_neg _ _ _ _ _ _ q302 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q298
                                                           have q304 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q300 (Oom.dot (Int.ofNat 1) q282 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                             (@Oom.C.add _ _)) q303
                                                           have q305 := Oom.fuse_cancel _ _ _ _ _ _ q18 q300 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q306 := Oom.fuse_both _ _ _ _ _ _ q305 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                           have q307 := Oom.fuse_pos _ _ _ _ _ _ q306 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q304)
                                                           have q308 := Oom.fuse_left _ _ _ _ _ _ q11 q300 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           let q309 := Oom.L (span fun (s : Fin (Scale.pageCount c) × Fin q2) => Scale.extFill c)
                                                           have q310 := Oom.fuse_cancel _ _ _ _ _ _ q308 q309 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q311 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                           have q312 := Oom.fuse_neg _ _ _ _ _ _ q311 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q307
                                                           have q313 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q309 (Oom.dot (Int.ofNat
                                                             (nat_lit 1)) q300 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q312
                                                           have q314 := Oom.fuse_cancel _ _ _ _ _ _ q18 q309 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q315 := Oom.fuse_both _ _ _ _ _ _ q314 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                           have q316 := Oom.fuse_pos _ _ _ _ _ _ q315 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q313)
                                                           have q317 := Oom.fuse_left _ _ _ _ _ _ q11 q309 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q318 := Oom.fuse_cancel _ _ _ _ _ _ q317 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q319 := Oom.fuse_both _ _ _ _ _ _ q318 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                           have q320 := Oom.fuse_neg _ _ _ _ _ _ q319 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q316
                                                           let q321 := peak fun (s : Fin (Scale.pageCount c) × Fin q2) => s.2.val
                                                           let q322 := Nat.clog (OfNat.ofNat (nat_lit 2)) q321
                                                           let q323 := max q322 (Nat.clog 2 1)
                                                           let q324 := q323 + 1
                                                           have q325 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q324))
                                                           have q328 := fun (q326 : Fin (Scale.pageCount c) × Fin q2) => Nat.le_trans (Nat.le_of_lt (@Oom.fin_lt q2 q326.2)) (Nat.le_refl q2)
                                                           have q329 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q328))
                                                           have q330 := Oom.Laws.L_leRow _ _ (Oom.C.div q217 (c.r ^ shield 2000))
                                                           let q331 := Oom.L (Nat.clog 2 (q217 / c.r ^ shield 2000))
                                                           have q332 := Oom.fuse_cancel _ _ _ _ _ _ q226 q331 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q333 := Oom.fuse_both _ _ _ _ _ _ q332 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q334 := Oom.fuse_neg _ _ _ _ _ _ q333 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q225
                                                           have q335 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q331 q231))) _ q330 q334
                                                           have q336 := Oom.fuse_cancel _ _ _ _ _ _ q18 q331 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q337 := Oom.fuse_both _ _ _ _ _ _ q336 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                           have q338 := Oom.fuse_pos _ _ _ _ _ _ q337 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q335)
                                                           have q339 := Oom.fuse_left _ _ _ _ _ _ q11 q331 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           let q340 := Oom.L (Nat.clog 2 q2)
                                                           have q341 := Oom.fuse_cancel _ _ _ _ _ _ q339 q340 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q342 := Oom.fuse_both _ _ _ _ _ _ q341 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q343 := Oom.fuse_neg _ _ _ _ _ _ q342 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q338
                                                           have q344 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q340 (Oom.dot (Int.ofNat 1) q331 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                             (@Oom.Push.cLog q2 _ (@Oom.eq_le q2 _ rfl))) q343
                                                           have q345 := Oom.fuse_cancel _ _ _ _ _ _ q18 q340 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q346 := Oom.fuse_both _ _ _ _ _ _ q345 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                           have q347 := Oom.fuse_pos _ _ _ _ _ _ q346 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q344)
                                                           have q348 := Oom.fuse_left _ _ _ _ _ _ q11 q340 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           let q349 := Oom.L q322
                                                           have q350 := Oom.fuse_cancel _ _ _ _ _ _ q348 q349 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q351 := Oom.fuse_both _ _ _ _ _ _ q350 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q352 := Oom.fuse_neg _ _ _ _ _ _ q351 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q347
                                                           have q353 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q349 (Oom.dot (Int.ofNat 1) q340 Oom.dotZ)))) _ q329 q352
                                                           have q354 := Oom.fuse_cancel _ _ _ _ _ _ q18 q349 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q355 := Oom.fuse_both _ _ _ _ _ _ q354 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q356 := Oom.fuse_pos _ _ _ _ _ _ q355 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q353)
                                                           have q357 := Oom.fuse_left _ _ _ _ _ _ q11 q349 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           let q358 := Oom.L q323
                                                           have q359 := Oom.fuse_cancel _ _ _ _ _ _ q357 q358 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q360 := Oom.fuse_both _ _ _ _ _ _ q359 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q361 := Oom.fuse_neg _ _ _ _ _ _ q360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q356
                                                           have q362 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q358 (Oom.dot (Int.ofNat 1) q349 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                             (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q358 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q323)) q361
                                                             (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q273 q358 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0)))
                                                             (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q272)
                                                           have q363 := Oom.fuse_cancel _ _ _ _ _ _ q18 q358 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                           have q365 := Oom.fuse_pos _ _ _ _ _ _ q364 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q362)
                                                           have q366 := Oom.fuse_left _ _ _ _ _ _ q11 q358 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           let q367 := Oom.L q324
                                                           have q368 := Oom.fuse_cancel _ _ _ _ _ _ q366 q367 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q369 := Oom.fuse_both _ _ _ _ _ _ q368 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q370 := Oom.fuse_neg _ _ _ _ _ _ q369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q365
                                                           have q371 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q367 (Oom.dot (Int.ofNat 1) q358 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                             (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q367 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q325 q370 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                                                             (@Oom.fuse_cancel _ _ _ _ _ _ q286 q367 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                             (@Eq.refl Bool true) _ _ q293)
                                                           have q372 := Oom.fuse_cancel _ _ _ _ _ _ q18 q367 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q373 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                           have q374 := Oom.fuse_pos _ _ _ _ _ _ q373 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q371)
                                                           have q375 := Oom.fuse_left _ _ _ _ _ _ q11 q367 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           let q376 := Oom.L (Nat.clog (OfNat.ofNat (nat_lit 2)) (q321 + OfNat.ofNat (nat_lit 1)))
                                                           have q377 := Oom.fuse_cancel _ _ _ _ _ _ q375 q376 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q378 := Oom.fuse_both _ _ _ _ _ _ q377 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                           have q379 := Oom.fuse_neg _ _ _ _ _ _ q378 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q374
                                                           have q380 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q376 (Oom.dot (Int.ofNat 1) q367 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                             (@Oom.C.add _ _)) q379
                                                           have q381 := Oom.fuse_cancel _ _ _ _ _ _ q18 q376 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                           have q383 := Oom.fuse_pos _ _ _ _ _ _ q382 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q380)
                                                           have q384 := Oom.fuse_left _ _ _ _ _ _ q11 q376 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           let q385 := Oom.L q3
                                                           have q386 := Oom.fuse_cancel _ _ _ _ _ _ q384 q385 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                           have q388 := Oom.fuse_neg _ _ _ _ _ _ q387 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q383
                                                           have q389 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q385 (Oom.dot (Int.ofNat 1) q376 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q3 _
                                                             (@Oom.eq_le q3 _ rfl)) q388
                                                           have q390 := Oom.fuse_cancel _ _ _ _ _ _ q18 q385 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q391 := Oom.fuse_both _ _ _ _ _ _ q390 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                           have q392 := Oom.fuse_pos _ _ _ _ _ _ q391 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q389)
                                                           have q393 := Oom.fuse_left _ _ _ _ _ _ q11 q385 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q394 := Oom.fuse_cancel _ _ _ _ _ _ q393 q24 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q395 := Oom.fuse_both _ _ _ _ _ _ q394 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                           have q396 := Oom.fuse_neg _ _ _ _ _ _ q395 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q392
                                                           have q397 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q24 (Oom.dot (Int.ofNat (nat_lit 1)) q309 Oom.dotZ))))
                                                             (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q24 (Oom.dot (Int.ofNat 1) q385 Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q4)) q320 q396
                                                           have q398 := Oom.fuse_left _ _ _ _ _ _ q18 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q399 := Oom.fuse_cancel _ _ _ _ _ _ q398 q24 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q400 := Oom.fuse_both _ _ _ _ _ _ q399 Oom.dotU (Int.negSucc 5) (Int.ofNat 2) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                           have q401 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q402 := Oom.fuse_both _ _ _ _ _ _ q401 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                                           have q403 := Oom.fuse_pos _ _ _ _ _ _ q402 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 16 rfl 4 (@Eq.refl Bool true)))
                                                           have q404 := Oom.fuse_pos _ _ _ _ _ _ q400 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q403 (Oom.FM.Forward.toHolds _ _ q397)
                                                           have q405 := Oom.fuse_neg _ _ _ _ _ _ q31 rfl rfl rfl false false q404
                                                           have q406 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000007)
                                                           have q407 := Oom.fuse_cancel _ _ _ _ _ _ q406 q82 (Int.negSucc 3999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q408 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000006)
                                                           have q409 := Oom.fuse_both _ _ _ _ _ _ q407 Oom.dotU (Int.negSucc 6) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q408
                                                           have q410 := Oom.fuse_pos _ _ _ _ _ _ q409 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q141
                                                           have q411 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 6) rfl
                                                           have q412 := Oom.fuse_pos _ _ _ _ _ _ q411 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q410 q161
                                                           have q413 := Oom.fuse_cancel _ _ _ _ _ _ q11 q23 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q414 := Oom.fuse_both _ _ _ _ _ _ q413 Oom.dotU (Int.negSucc 0) (Int.ofNat 6) (Int.negSucc 6) rfl
                                                           have q415 := Oom.fuse_neg _ _ _ _ _ _ q414 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q412
                                                           have q416 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q27 q405 q415)
                                                           have q417 := Oom.fuse_cancel _ _ _ _ _ _ q18 q23 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                                                           have q419 := Oom.fuse_pos _ _ _ _ _ _ q418 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q416
                                                           have q420 := Oom.fuse_left _ _ _ _ _ _ q11 q23 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q421 := Oom.fuse_cancel _ _ _ _ _ _ q420 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q422 := Oom.fuse_both _ _ _ _ _ _ q421 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                                           have q423 := Oom.fuse_neg _ _ _ _ _ _ q422 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q419
                                                           have q424 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + (0 + 0)))
                                                           have q425 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                                           have q426 := Oom.fuse_both _ _ _ _ _ _ q267 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q427 := Oom.fuse_pos _ _ _ _ _ _ q426 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                           have q428 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q427
                                                           have q429 := Oom.fuse_cancel _ _ _ _ _ _ q264 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q430 := Oom.fuse_both _ _ _ _ _ _ q429 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q431 := Oom.fuse_neg _ _ _ _ _ _ q430 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q269
                                                           have q432 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                             (And.right q425) q431 q428
                                                           have q433 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q434 := Oom.fuse_both _ _ _ _ _ _ q433 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                           have q435 := Oom.fuse_pos _ _ _ _ _ _ q434 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q432)
                                                           have q436 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                           have q437 := Oom.fuse_cancel _ _ _ _ _ _ q436 (Oom.L (0 + (0 + 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q438 := Oom.fuse_both _ _ _ _ _ _ q437 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                           have q439 := Oom.fuse_neg _ _ _ _ _ _ q438 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q435
                                                           have q440 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + (0 + 0))) (Oom.dot (Int.ofNat 1) (Oom.L
                                                             (0 + 0)) Oom.dotZ)))) _ _ (And.right (And.right q424)) q439 (@Oom.FM.Forward.constImp _ _ q427)
                                                           have q441 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.L (0 + (0 + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                           have q442 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                           have q443 := Oom.fuse_pos _ _ _ _ _ _ q442 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                             (Oom.FM.Forward.toHolds _ _ q440)
                                                           have q444 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.ofNat 4) q10 Oom.dotZ)))) _ q443
                                                           have q445 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.ofNat 1) q23 Oom.dotZ)))) _ _ q21 q423 q444
                                                           have q446 := Oom.fuse_pos _ _ _ _ _ _ q20 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q445)
                                                           have q447 := Oom.fuse_neg _ _ _ _ _ _ q16 rfl rfl rfl false false q446
                                                           have q448 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 39999999999999999999999999999999999999998) (Int.ofNat 1)
                                                           have q449 := Oom.fuse_right _ _ _ _ _ _ q448 q82 (Int.negSucc 999999999999999999) (Int.negSucc 39999999999999999999999999999999999999997999999999999999999) rfl
                                                           have q450 := Oom.fuse_cancel _ _ _ _ _ _ q449 q10 (Int.negSucc 39999999999999999999999999999999999999997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q451 := Oom.fuse_both _ _ _ _ _ _ q450 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                           have q452 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 39999999999999999999999999999999999999998000000000000000000)
                                                             (Int.ofNat 39999999999999999999999999999999999999997999999999999999999999999999999999999999999999999999999999999999999999997)
                                                           have q453 := Oom.fuse_cancel _ _ _ _ _ _ q452 q82 (Int.negSucc 39999999999999999999999999999999999999997999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q454 := @Eq.refl ℤ (Int.negSucc 39999999999999999999999999999999999999997999999999999999999999999999999999999999999999999999999999999999999999996)
                                                           have q455 := Oom.fuse_both _ _ _ _ _ _ q453 Oom.dotU (Int.ofNat 3) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q454
                                                           have q456 := Oom.fuse_pos _ _ _ _ _ _ q455 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q141
                                                           have q457 := Oom.fuse_pos _ _ _ _ _ _ q451 rfl rfl rfl true _ q456 q161
                                                           let q459 := Oom.L (c.h ^ 8)
                                                           have q462 := Oom.fuse_right _ _ _ _ _ _ q9 q10 (Int.negSucc 79999999999999999999999999999999999999999) (Int.ofNat 80000000000000000000000000000000000000000) rfl
                                                           have q463 := Oom.fuse_left _ _ _ _ _ _ q462 q459 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q464 := Oom.fuse_cancel _ _ _ _ _ _ q463 q14 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q465 := Oom.fuse_both _ _ _ _ _ _ q464 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q466 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.h ^ 8)) _ (@Eq.refl ℕ 8) (@Eq.refl Bool true)
                                                           have q467 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 8)
                                                           have q468 := Oom.fuse_right _ _ _ _ _ _ q467 q10 (Int.negSucc 79999999999999999999999999999999999999999) (Int.ofNat 10000000000000000000000000000000000000000) rfl
                                                           have q469 := Oom.fuse_left _ _ _ _ _ _ q468 (Oom.L c.h) (Int.negSucc 7) (Int.negSucc 0) rfl
                                                           have q470 := Oom.fuse_cancel _ _ _ _ _ _ q469 q459 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q471 := Oom.fuse_both _ _ _ _ _ _ q470 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           let q473 := Oom.L (c.p ^ shield 10000)
                                                           have q475 := fun (q472 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.h) (Oom.dot (Int.negSucc 0) q473 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                             (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.h_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q473 _ _ _ rfl) q472)
                                                           have q476 := Oom.fuse_right _ _ _ _ _ _ q9 q10 (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 10000000000000000000000000000000000000000) rfl
                                                           have q477 := Oom.fuse_left _ _ _ _ _ _ q476 q473 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q478 := Oom.fuse_cancel _ _ _ _ _ _ q477 (Oom.L c.h) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q479 := Oom.fuse_both _ _ _ _ _ _ q478 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q480 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                                           have q481 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                                                           have q482 := Oom.fuse_right _ _ _ _ _ _ q481 q10 (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                           have q483 := Oom.fuse_left _ _ _ _ _ _ q482 (Oom.L c.p) (Int.negSucc 9999) (Int.negSucc 0) rfl
                                                           have q484 := Oom.fuse_cancel _ _ _ _ _ _ q483 q473 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q485 := Oom.fuse_both _ _ _ _ _ _ q484 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                           let q487 := Oom.L (2 ^ c.dp)
                                                           have q489 := fun (q486 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) q487 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                             (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q487 _ _ _ rfl) q486)
                                                           have q490 := Oom.fuse_right _ _ _ _ _ _ q9 q10 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                           have q491 := Oom.fuse_left _ _ _ _ _ _ q490 q487 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q492 := Oom.fuse_cancel _ _ _ _ _ _ q491 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q493 := Oom.fuse_both _ _ _ _ _ _ q492 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           let q495 := Oom.V (shield 1000000000000000000 * c.S)
                                                           have q497 := fun (q494 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dp) (Oom.dot (Int.negSucc 0) q495 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                             (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q495 _ _ _ rfl) q494)
                                                           have q498 := Oom.fuse_right _ _ _ _ _ _ q90 q10 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                           have q499 := Oom.fuse_left _ _ _ _ _ _ q498 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                           have q500 := Oom.fuse_cancel _ _ _ _ _ _ q499 q495 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q501 := Oom.fuse_both _ _ _ _ _ _ q500 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           let q503 := Oom.V (shield 1000000000000000000 * c.dS)
                                                           have q505 := fun (q502 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q503 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                             (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q503 _ _ _ rfl) q502)
                                                           have q506 := Oom.fuse_right _ _ _ _ _ _ q9 q10 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                           have q507 := Oom.fuse_left _ _ _ _ _ _ q506 q503 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q508 := Oom.fuse_cancel _ _ _ _ _ _ q507 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q509 := Oom.fuse_both _ _ _ _ _ _ q508 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q510 := Oom.fuse_cancel _ _ _ _ _ _ q17 q10 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                           have q511 := Oom.fuse_cancel _ _ _ _ _ _ q510 q503 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q512 := Oom.fuse_both _ _ _ _ _ _ q511 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q513 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q503 (Oom.dot (Int.negSucc 999999999999999999) q10 Oom.dotZ)))
                                                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                           have q514 := Oom.fuse_pos _ _ _ _ _ _ q512 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q513
                                                           have q515 := Oom.fuse_neg _ _ _ _ _ _ q509 rfl rfl rfl false false q514
                                                           have q516 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q505 q515)
                                                           have q517 := Oom.fuse_cancel _ _ _ _ _ _ q510 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q518 := Oom.fuse_both _ _ _ _ _ _ q517 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q519 := Oom.fuse_pos _ _ _ _ _ _ q518 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q516
                                                           have q520 := Oom.fuse_neg _ _ _ _ _ _ q501 rfl rfl rfl false false q519
                                                           have q521 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q495 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q520
                                                           have q522 := Oom.fuse_cancel _ _ _ _ _ _ q17 q10 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                           have q523 := Oom.fuse_cancel _ _ _ _ _ _ q522 q495 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q524 := Oom.fuse_both _ _ _ _ _ _ q523 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q525 := Oom.fuse_pos _ _ _ _ _ _ q524 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q521)
                                                           have q526 := Oom.fuse_left _ _ _ _ _ _ q490 q495 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q527 := Oom.fuse_cancel _ _ _ _ _ _ q526 (Oom.V c.dp) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q528 := Oom.fuse_both _ _ _ _ _ _ q527 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q529 := Oom.fuse_neg _ _ _ _ _ _ q528 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q525
                                                           have q530 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q497 q529)
                                                           have q531 := Oom.fuse_cancel _ _ _ _ _ _ q522 (Oom.V c.dp) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q532 := Oom.fuse_both _ _ _ _ _ _ q531 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q533 := Oom.fuse_pos _ _ _ _ _ _ q532 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q530
                                                           have q534 := Oom.fuse_left _ _ _ _ _ _ q490 (Oom.V c.dp) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                           have q535 := Oom.fuse_cancel _ _ _ _ _ _ q534 q487 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q536 := Oom.fuse_both _ _ _ _ _ _ q535 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q537 := Oom.fuse_neg _ _ _ _ _ _ q536 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q533
                                                           have q538 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q487 (Oom.dot (Int.negSucc 0) (Oom.V c.dp) Oom.dotZ)))) _
                                                             (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp))) q537
                                                           have q539 := Oom.fuse_cancel _ _ _ _ _ _ q522 q487 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q540 := Oom.fuse_both _ _ _ _ _ _ q539 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q541 := Oom.fuse_pos _ _ _ _ _ _ q540 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q538)
                                                           have q542 := Oom.fuse_neg _ _ _ _ _ _ q493 rfl rfl rfl false false q541
                                                           have q543 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q489 q542)
                                                           have q544 := Oom.fuse_cancel _ _ _ _ _ _ q522 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q545 := Oom.fuse_both _ _ _ _ _ _ q544 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q546 := Oom.fuse_pos _ _ _ _ _ _ q545 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q543
                                                           have q547 := Oom.fuse_neg _ _ _ _ _ _ q485 rfl rfl rfl false false q546
                                                           have q548 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q473 (Oom.dot (Int.negSucc 9999) (Oom.L c.p) Oom.dotZ)))) _ q480 q547
                                                           have q549 := Oom.fuse_cancel _ _ _ _ _ _ q17 q10 (Int.ofNat 10000000000000000000000000000000000000000) (Int.negSucc 9999999999999999999999999999999999999999) rfl
                                                           have q550 := Oom.fuse_cancel _ _ _ _ _ _ q549 q473 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q551 := Oom.fuse_both _ _ _ _ _ _ q550 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q552 := Oom.fuse_pos _ _ _ _ _ _ q551 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q548)
                                                           have q553 := Oom.fuse_neg _ _ _ _ _ _ q479 rfl rfl rfl false false q552
                                                           have q554 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q475 q553)
                                                           have q555 := Oom.fuse_cancel _ _ _ _ _ _ q549 (Oom.L c.h) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q556 := Oom.fuse_both _ _ _ _ _ _ q555 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q557 := Oom.fuse_pos _ _ _ _ _ _ q556 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q554
                                                           have q558 := Oom.fuse_neg _ _ _ _ _ _ q471 rfl rfl rfl false false q557
                                                           have q559 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q459 (Oom.dot (Int.negSucc 7) (Oom.L c.h) Oom.dotZ)))) _ q466 q558
                                                           have q560 := Oom.fuse_cancel _ _ _ _ _ _ q17 q10 (Int.ofNat 80000000000000000000000000000000000000000) (Int.negSucc 79999999999999999999999999999999999999999) rfl
                                                           have q561 := Oom.fuse_cancel _ _ _ _ _ _ q560 q459 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q562 := Oom.fuse_both _ _ _ _ _ _ q561 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                           have q563 := Oom.fuse_pos _ _ _ _ _ _ q562 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q559)
                                                           have q564 := Oom.fuse_neg _ _ _ _ _ _ q465 rfl rfl rfl true true q563
                                                           have q566 := Oom.fuse_both _ _ _ _ _ _ q259 q10 (Int.ofNat 4) (Int.negSucc 79999999999999999999999999999999999999999) (Int.negSucc 39999999999999999999999999999999999999997) rfl
                                                           have q567 := Oom.fuse_cancel _ _ _ _ _ _ q566 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                           have q568 := Oom.fuse_both _ _ _ _ _ _ q567 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 6))
                                                           have q571 := fun (q1 : Nat.lt (c.h ^ 8) q7) => have q461 := (fun (q458 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q14 (Oom.dot
                                                             (Int.negSucc 0) q459 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q459 q14 _ _ rfl) q458) :);
                                                             have q565 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q461 q564) :); have q569 := (Oom.fuse_pos _ _ _ _ _ _ q568 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                             (@Eq.refl Bool true) false _ q457 q565 :); (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q14 (Oom.dot
                                                                                                           (Int.ofNat 1) q12 Oom.dotZ)))) _ _ (And.right q8) q447 (@Oom.FM.Forward.constImp _ _ q427) q569 :)
                                                           exact Nat.le_of_not_gt q571)

namespace Validator

variable (v : Validator c A S K)

/-- Issue validator jobs (one per base). -/
def jobs (args : I → A) (r : Form c I K) (src : I → S → c.Inner) : I → c.Job :=
  fun i => v.job (args i) (r i) (src i)

set_option maxHeartbeats 4000000 in
/-- Circuit using bulk lookup for keys: reports and parameters short; source addresses
needn't be. -/
lemma jobs_gates [Fintype I] [Bus A] [Finite (Pin A)] [Finite K]
    (small : 2 * width (A × Report c K) ≤ c.h)
    (bases : Nat.card I ≤ c.E / c.H * c.p ^ 8) :
    Gates (fun p : (I → A) × Form c I K × (I → S → c.Inner) =>
      v.jobs p.1 p.2.1 p.2.2) (toll c ⌜200000⌝) := by
  change Gates (fun p : (I → A) × Form c I K × (I → S → c.Inner) =>
    let keys := tabulate c v.key (fun i => (p.1 i, p.2.1 i)) small
    fun i => (⟨v.ports.size, keys i, fun j => inner (p.2.2 i (v.ports.name j))⟩ : c.Job)) _
  (suffices q0 : ((tally fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 2) ^ shield (OfNat.ofNat (nat_lit 1000)) * sortCost (OfNat.ofNat (nat_lit 2) ^ (c.h / OfNat.ofNat (nat_lit 2)) + Nat.card I)
     (c.h + width (Scale.TaskKey c)) + tally fun (i : I) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + tally fun (i : Scale.Size c) => OfNat.ofNat (nat_lit 0) + c.h ^ OfNat.ofNat (nat_lit 8)) + OfNat.ofNat (nat_lit 0)) ≤ toll c
     (shield (OfNat.ofNat (nat_lit 200000))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4 qi5
      have q2 := @Cost.own ((I → A) × Form c I K × (I → S → Scale.Inner c)) instBusProd
      have q3 := Cost.fst (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q2)
      have q5 := fun (q1 : I) => have q4 := (Cost.eval (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q2) q1 :); (Cost.pair q4 (Cost.eval q3 q1) :)
      have q6 := @Cost.lam _ _ _ (@Finite.of_fintype I qi2) _ _ _ _ q5
      have q8 := @instFinitePinForall _ _ _ qi5 (fun (q7 : K) => @instFinitePinFin (rad c))
      have q9 := @Finite.of_fintype (Fin (Scale.keyBits c)) (Fin.fintype (Scale.keyBits c))
      have q11 := fun (q10 : Fin (Scale.keyBits c)) => instFinitePinBool
      have q12 := @Circuit.tabulate_gates _ _ _ _ _ (@instFinitePinProd _ _ _ _ qi4 q8) (@instFinitePinForall _ _ _ q9 q11) (@Finite.of_fintype I qi2) _ v.key small
      have q14 := @Finite.of_fintype (Scale.Size c) (Fin.fintype (Scale.maxInputs c))
      have q16 := @Cost.weaken _ _ _ (I → Scale.TaskKey c) _ instBusForall _ (fun s => s) q2 (fun s => tabulate c v.key (fun i => (s.1 i, s.2.1 i)) small)
      have q20 := @Cost.const ((I → A) × Form c I K × (I → S → Scale.Inner c)) (Scale.Size c) instBusFin (Deck.add (Deck.own ((I → A) × Form c I K × (I → S → Scale.Inner c))) fun s => tabulate c v.key (fun i =>
        (s.1 i, s.2.1 i)) small) v.ports.size
      have q22 := fun (q13 : I) => have q18 := (fun (q15 : Scale.Size c) => have q17 := (Cost.eval (Cost.eval (Cost.snd (Cost.snd q16)) q13) (v.ports.name q15) :); (Cost.map q17 (@inner_gates c) :) :); have q19 := (Cost.pair
        (@Cost.eval _ _ _ I _ _ _ (@Cost.last _ _ _ _ _) q13) (@Cost.lam _ _ _ q14 _ _ _ _ q18) :); (Cost.map (Cost.pair q20 q19) (Scale.Job.bus_mk c) :)
      have q23 := @Cost.lam _ _ _ (@Finite.of_fintype I qi2) _ _ _ _ q22
      exact Cost.le (Cost.bind (Cost.map q6 q12) q23) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                             rename_i qi1 _ _ _
                                                             have q2 := @Finite.of_fintype I qi1
                                                             let q3 := 2 ^ (c.h / 2)
                                                             let q4 := q3 + Nat.card I
                                                             let q5 := Scale.keyBits c
                                                             let q6 := c.h + width (Fin q5 → Bool)
                                                             let q7 := sortCost q4 q6
                                                             let q8 := 2 ^ shield 1000 * q7
                                                             let q9 := (tally fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + q8
                                                             let q10 := Scale.maxInputs c
                                                             have q11 := @Finite.of_fintype (Fin q10) (Fin.fintype q10)
                                                             let q12 := tally fun (i : Fin q10) => OfNat.ofNat (nat_lit 0) + c.h ^ OfNat.ofNat (nat_lit 8)
                                                             let q13 := 0 + q12
                                                             let q14 := 0 + q13
                                                             let q15 := q14 + 0
                                                             let q16 := tally fun (i : I) => q15
                                                             let q17 := q9 + q16
                                                             have q18 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q17))
                                                             have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                             let q20 := Oom.V c.S
                                                             have q21 := Oom.fuse_right _ _ _ _ _ _ q19 q20 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                             let q22 := Oom.V c.dp
                                                             have q23 := Oom.fuse_right _ _ _ _ _ _ q21 q22 (Int.ofNat 90136) (Int.negSucc 90135) rfl
                                                             let q24 := Oom.V c.dJ
                                                             have q25 := Oom.fuse_right _ _ _ _ _ _ q23 q24 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                             let q26 := Oom.V c.dT
                                                             have q27 := Oom.fuse_right _ _ _ _ _ _ q25 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             let q28 := Oom.V c.h
                                                             have q29 := Oom.fuse_right _ _ _ _ _ _ q27 q28 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             let q30 := Oom.L q9
                                                             have q31 := Oom.fuse_left _ _ _ _ _ _ q29 q30 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             let q32 := Oom.L q17
                                                             have q33 := Oom.fuse_cancel _ _ _ _ _ _ q31 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                             have q35 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                                             have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 q20 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                             have q37 := Oom.fuse_both _ _ _ _ _ _ q36 q22 (Int.negSucc 90135) (Int.ofNat 40008) (Int.negSucc 25063) rfl
                                                             have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 q24 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                             have q39 := Oom.fuse_cancel _ _ _ _ _ _ q38 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q30 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 1082) (Int.ofNat 541) rfl
                                                             have q43 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 25064) (Int.ofNat 1)
                                                             have q44 := Oom.fuse_right _ _ _ _ _ _ q43 q20 (Int.negSucc 999999999999999999) (Int.negSucc 25063999999999999999999) rfl
                                                             have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q22 (Int.negSucc 25063) (Int.ofNat 1) rfl
                                                             have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 541) (Int.ofNat 0) (Int.ofNat 541) (@Eq.refl ℤ (Int.ofNat 541))
                                                             have q47 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 25064000000000000000000) (Int.ofNat 1)
                                                             have q48 := Oom.fuse_right _ _ _ _ _ _ q47 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 25063999999999999999999999999999999999999) rfl
                                                             have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 q20 (Int.negSucc 25063999999999999999999) (Int.ofNat 1) rfl
                                                             have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 541) (Int.ofNat 0) (Int.ofNat 541) (@Eq.refl ℤ (Int.ofNat 541))
                                                             have q51 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 25064000000000000000000000000000000000000) (Int.ofNat 1)
                                                             have q52 := Oom.fuse_right _ _ _ _ _ _ q51 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 25063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                             have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 (Oom.V c.dS) (Int.negSucc 25063999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 541) (Int.ofNat 0) (Int.ofNat 541) (@Eq.refl ℤ (Int.ofNat 541))
                                                             have q57 := fun (q55 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V
                                                               (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q55)
                                                             have q58 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                             have q59 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q58)
                                                             have q60 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                             have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                             have q63 := Oom.fuse_pos _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q59
                                                             have q64 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                             have q67 := Oom.fuse_neg _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q63
                                                             have q68 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q57 q67)
                                                             have q69 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 25064000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 25063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999459)
                                                             have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.V c.M) (Int.negSucc 25063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                               (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q71 := @Eq.refl ℤ (Int.negSucc 25063999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999458)
                                                             have q72 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 541) (Int.negSucc 999999999999999999) (Int.negSucc 0) q71
                                                             have q73 := Oom.fuse_pos _ _ _ _ _ _ q72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             let q75 := Oom.V (shield 1000000000000000000 * c.R)
                                                             have q77 := fun (q74 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q75 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                               (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q75 _ _ _ rfl) q74)
                                                             have q78 := Oom.fuse_right _ _ _ _ _ _ q19 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                                             have q79 := Oom.fuse_left _ _ _ _ _ _ q78 q75 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q80 := Oom.fuse_cancel _ _ _ _ _ _ q79 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q82 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                             have q83 := Oom.fuse_right _ _ _ _ _ _ q82 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                             have q84 := Oom.fuse_left _ _ _ _ _ _ q83 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                                             have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q75 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             let q88 := Oom.V (shield 1000000000000000000 * c.R0)
                                                             have q90 := fun (q87 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q88 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                               (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q88 _ _ _ rfl) q87)
                                                             have q91 := Oom.fuse_right _ _ _ _ _ _ q19 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                             have q92 := Oom.fuse_left _ _ _ _ _ _ q91 q88 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q93 := Oom.fuse_cancel _ _ _ _ _ _ q92 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q95 := Oom.fuse_right _ _ _ _ _ _ q82 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                             have q96 := Oom.fuse_left _ _ _ _ _ _ q95 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                             have q97 := Oom.fuse_cancel _ _ _ _ _ _ q96 q88 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q101 := fun (q99 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) (Oom.V
                                                               (shield 1000000000000000000 * c.M)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q99)
                                                             have q102 := Oom.fuse_right _ _ _ _ _ _ q19 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                             have q103 := Oom.fuse_left _ _ _ _ _ _ q102 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q106 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.V c.M) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                             have q107 := Oom.fuse_cancel _ _ _ _ _ _ q106 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q109 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.M)) (Oom.dot (Int.negSucc 999999999999999999)
                                                               (Oom.V c.M) Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                             have q110 := Oom.fuse_pos _ _ _ _ _ _ q108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q109
                                                             have q111 := Oom.fuse_neg _ _ _ _ _ _ q105 rfl rfl rfl false false q110
                                                             have q112 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q101 q111)
                                                             have q113 := Oom.fuse_cancel _ _ _ _ _ _ q106 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q115 := Oom.fuse_pos _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q112
                                                             have q116 := Oom.fuse_neg _ _ _ _ _ _ q98 rfl rfl rfl false false q115
                                                             have q117 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q88 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q116
                                                             have q118 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.V c.M) (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                             have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 q88 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q121 := Oom.fuse_pos _ _ _ _ _ _ q120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q117)
                                                             have q122 := Oom.fuse_neg _ _ _ _ _ _ q94 rfl rfl rfl false false q121
                                                             have q123 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q90 q122)
                                                             have q124 := Oom.fuse_cancel _ _ _ _ _ _ q118 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q126 := Oom.fuse_pos _ _ _ _ _ _ q125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q123
                                                             have q127 := Oom.fuse_neg _ _ _ _ _ _ q86 rfl rfl rfl false false q126
                                                             have q128 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q75 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q127
                                                             have q129 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.V c.M) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                               (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                             have q130 := Oom.fuse_cancel _ _ _ _ _ _ q129 q75 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q132 := Oom.fuse_pos _ _ _ _ _ _ q131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q128)
                                                             have q133 := Oom.fuse_neg _ _ _ _ _ _ q81 rfl rfl rfl false false q132
                                                             have q134 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q77 q133)
                                                             have q135 := Oom.fuse_pos _ _ _ _ _ _ q54 rfl rfl rfl true _ q73 q134
                                                             have q138 := fun (q136 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q20 (Oom.dot (Int.negSucc 0) (Oom.V
                                                               (shield 1000000000000000000 * c.dS)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q20 _ _ rfl) q136)
                                                             have q139 := Oom.fuse_right _ _ _ _ _ _ q19 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                             have q140 := Oom.fuse_left _ _ _ _ _ _ q139 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q141 := Oom.fuse_cancel _ _ _ _ _ _ q140 q20 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q142 := Oom.fuse_both _ _ _ _ _ _ q141 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q143 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.V c.dS) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                             have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q146 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dS)) (Oom.dot (Int.negSucc 999999999999999999)
                                                               (Oom.V c.dS) Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                             have q147 := Oom.fuse_pos _ _ _ _ _ _ q145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q146
                                                             have q148 := Oom.fuse_neg _ _ _ _ _ _ q142 rfl rfl rfl false false q147
                                                             have q149 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q138 q148)
                                                             have q150 := Oom.fuse_pos _ _ _ _ _ _ q50 rfl rfl rfl true _ q135 q149
                                                             have q153 := fun (q151 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q22 (Oom.dot (Int.negSucc 0) (Oom.V
                                                               (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q22 _ _ rfl) q151)
                                                             have q154 := Oom.fuse_right _ _ _ _ _ _ q19 q20 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                             have q155 := Oom.fuse_left _ _ _ _ _ _ q154 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q156 := Oom.fuse_cancel _ _ _ _ _ _ q155 q22 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q158 := Oom.fuse_cancel _ _ _ _ _ _ q60 q20 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                             have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q161 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot
                                                               (Int.negSucc 999999999999999999) q20 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                             have q162 := Oom.fuse_pos _ _ _ _ _ _ q160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q161
                                                             have q163 := Oom.fuse_neg _ _ _ _ _ _ q157 rfl rfl rfl false false q162
                                                             have q164 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q153 q163)
                                                             have q165 := Oom.fuse_pos _ _ _ _ _ _ q46 rfl rfl rfl true _ q150 q164
                                                             have q166 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
                                                             have q167 := Oom.fuse_right _ _ _ _ _ _ q21 q22 (Int.ofNat 40008) (Int.negSucc 40007) rfl
                                                             have q168 := Oom.fuse_right _ _ _ _ _ _ q167 q24 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                             have q169 := Oom.fuse_right _ _ _ _ _ _ q168 q26 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q170 := Oom.fuse_right _ _ _ _ _ _ q169 q28 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             let q171 := Oom.L q8
                                                             have q172 := Oom.fuse_left _ _ _ _ _ _ q170 q171 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q173 := Oom.fuse_cancel _ _ _ _ _ _ q172 q30 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q174 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.ofNat 0) (Int.ofNat 1082) (Int.negSucc 1081) rfl
                                                             have q175 := Oom.fuse_cancel _ _ _ _ _ _ q60 q20 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                             have q176 := Oom.fuse_cancel _ _ _ _ _ _ q175 q22 (Int.negSucc 40007) (Int.ofNat 40008) rfl
                                                             have q177 := Oom.fuse_cancel _ _ _ _ _ _ q176 q24 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                             have q178 := Oom.fuse_cancel _ _ _ _ _ _ q177 q26 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q179 := Oom.fuse_cancel _ _ _ _ _ _ q178 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q180 := Oom.fuse_cancel _ _ _ _ _ _ q179 q171 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.negSucc 1081) (Int.ofNat 1082) (Int.ofNat 0) rfl
                                                             let q183 := Oom.L q7
                                                             have q186 := fun (q182 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q171 (Oom.dot (Int.ofNat 1) q183 (Oom.dot (Int.ofNat 1) (Oom.L
                                                               (2 ^ shield 1000)) Oom.dotZ))))) (q184 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q171 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _
                                                               (@Eq.refl ℕ q8)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q171 _ _ _ (@Oom.Order.step _ _ _ q183 _ _ rfl) rfl) q182) q184
                                                             have q187 := Oom.fuse_left _ _ _ _ _ _ q170 (Oom.L (2 ^ shield 1000)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q188 := Oom.fuse_left _ _ _ _ _ _ q187 q183 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q189 := Oom.fuse_cancel _ _ _ _ _ _ q188 q171 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q190 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.ofNat 0) (Int.ofNat 1082) (Int.negSucc 1081) (@Eq.refl ℤ (Int.negSucc 1081))
                                                             have q191 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 1000))
                                                             have q192 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1000) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000)) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (shield_eq 1000)))
                                                             have q193 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.V (shield 1000)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.negSucc 999) (Int.ofNat 1000) (Int.ofNat 0) rfl
                                                             have q195 := Oom.fuse_pos _ _ _ _ _ _ q194 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q192
                                                             have q196 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.V (shield 1000)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 (Oom.L (2 ^ shield 1000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000) (Int.negSucc 999) (@Eq.refl ℤ (Int.negSucc 999))
                                                             have q199 := Oom.fuse_neg _ _ _ _ _ _ q198 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q195
                                                             have q200 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000)) (Oom.dot (Int.ofNat 1) (Oom.V
                                                               (shield 1000)) Oom.dotZ)))) _ q191 q199
                                                             have q201 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.L (2 ^ shield 1000)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.negSucc 999) (Int.ofNat 1000) (Int.ofNat 0) rfl
                                                             have q203 := Oom.fuse_pos _ _ _ _ _ _ q202 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q200)
                                                             let q205 := 1 + q4
                                                             let q206 := 2 ^ shield 64 * q205
                                                             let q207 := Nat.clog 2 q4
                                                             let q208 := 1 + q207
                                                             let q209 := q208 ^ 2
                                                             let q210 := q206 * q209
                                                             let q211 := q208 + q6
                                                             let q212 := Oom.L (q210 * q211)
                                                             let q213 := Oom.L q211
                                                             let q214 := Oom.L q210
                                                             have q217 := fun (q204 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q212 (Oom.dot (Int.ofNat 1) q213 (Oom.dot (Int.ofNat 1) q214 Oom.dotZ)))))
                                                               (q215 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q212 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q210 q211 _ rfl)
                                                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q212 _ _ _ (@Oom.Order.step _ _ q214 q213 _ _ rfl) rfl) q204) q215
                                                             have q218 := Oom.fuse_left _ _ _ _ _ _ q170 q214 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q219 := Oom.fuse_left _ _ _ _ _ _ q218 q213 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q220 := Oom.fuse_cancel _ _ _ _ _ _ q219 q212 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.ofNat 0) (Int.ofNat 82) (Int.negSucc 81) (@Eq.refl ℤ (Int.negSucc 81))
                                                             have q222 := Oom.fuse_left _ _ _ _ _ _ q60 q20 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                             have q223 := Oom.fuse_both _ _ _ _ _ _ q222 q22 (Int.negSucc 40007) (Int.ofNat 10000) (Int.negSucc 30007) rfl
                                                             have q224 := Oom.fuse_left _ _ _ _ _ _ q223 q24 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                             have q225 := Oom.fuse_left _ _ _ _ _ _ q224 q26 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q226 := Oom.fuse_left _ _ _ _ _ _ q225 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q227 := Oom.fuse_left _ _ _ _ _ _ q226 q214 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q228 := Oom.fuse_cancel _ _ _ _ _ _ q227 q213 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.negSucc 81) (Int.ofNat 6) (Int.negSucc 75) rfl
                                                             have q230 := Oom.fuse_cancel _ _ _ _ _ _ q175 q22 (Int.negSucc 30007) (Int.ofNat 30008) rfl
                                                             have q231 := Oom.fuse_cancel _ _ _ _ _ _ q230 q24 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                             have q232 := Oom.fuse_cancel _ _ _ _ _ _ q231 q26 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q233 := Oom.fuse_cancel _ _ _ _ _ _ q232 q28 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q234 := Oom.fuse_cancel _ _ _ _ _ _ q233 q214 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.negSucc 75) (Int.ofNat 76) (Int.ofNat 0) rfl
                                                             let q237 := Oom.L q209
                                                             let q238 := Oom.L q206
                                                             have q241 := fun (q236 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q214 (Oom.dot (Int.ofNat 1) q237 (Oom.dot (Int.ofNat 1) q238 Oom.dotZ)))))
                                                               (q239 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q214 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q210))
                                                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q214 _ _ _ (@Oom.Order.step _ _ q238 q237 _ _ rfl) rfl) q236) q239
                                                             have q242 := Oom.fuse_right _ _ _ _ _ _ q21 q22 (Int.ofNat 30008) (Int.negSucc 30007) rfl
                                                             have q243 := Oom.fuse_right _ _ _ _ _ _ q242 q24 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                             have q244 := Oom.fuse_right _ _ _ _ _ _ q243 q26 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q245 := Oom.fuse_right _ _ _ _ _ _ q244 q28 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q246 := Oom.fuse_left _ _ _ _ _ _ q245 q238 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q247 := Oom.fuse_left _ _ _ _ _ _ q246 q237 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q248 := Oom.fuse_cancel _ _ _ _ _ _ q247 q214 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q249 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.ofNat 0) (Int.ofNat 76) (Int.negSucc 75) rfl
                                                             have q250 := Oom.fuse_both _ _ _ _ _ _ q222 q22 (Int.negSucc 30007) (Int.ofNat 20000) (Int.negSucc 10007) rfl
                                                             have q251 := Oom.fuse_left _ _ _ _ _ _ q250 q24 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                             have q252 := Oom.fuse_left _ _ _ _ _ _ q251 q26 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q253 := Oom.fuse_left _ _ _ _ _ _ q252 q28 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q254 := Oom.fuse_left _ _ _ _ _ _ q253 q238 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q255 := Oom.fuse_cancel _ _ _ _ _ _ q254 q237 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q256 := Oom.fuse_both _ _ _ _ _ _ q255 Oom.dotU (Int.negSucc 75) (Int.ofNat 10) (Int.negSucc 65) rfl
                                                             have q257 := Oom.fuse_cancel _ _ _ _ _ _ q175 q22 (Int.negSucc 10007) (Int.ofNat 10008) rfl
                                                             have q258 := Oom.fuse_cancel _ _ _ _ _ _ q257 q24 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                             have q259 := Oom.fuse_cancel _ _ _ _ _ _ q258 q26 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q260 := Oom.fuse_cancel _ _ _ _ _ _ q259 q28 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q261 := Oom.fuse_cancel _ _ _ _ _ _ q260 q238 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.negSucc 65) (Int.ofNat 66) (Int.ofNat 0) rfl
                                                             let q264 := Oom.L q205
                                                             have q267 := fun (q263 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q238 (Oom.dot (Int.ofNat 1) q264 (Oom.dot (Int.ofNat 1) (Oom.L
                                                               (2 ^ shield 64)) Oom.dotZ))))) (q265 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q238 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _
                                                               (@Eq.refl ℕ q206)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q238 _ _ _ (@Oom.Order.step _ _ _ q264 _ _ rfl) rfl) q263) q265
                                                             have q268 := Oom.fuse_right _ _ _ _ _ _ q21 q22 (Int.ofNat 10008) (Int.negSucc 10007) rfl
                                                             have q269 := Oom.fuse_right _ _ _ _ _ _ q268 q24 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                             have q270 := Oom.fuse_right _ _ _ _ _ _ q269 q26 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q271 := Oom.fuse_right _ _ _ _ _ _ q270 q28 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q272 := Oom.fuse_left _ _ _ _ _ _ q271 (Oom.L (2 ^ shield 64)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q273 := Oom.fuse_left _ _ _ _ _ _ q272 q264 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q274 := Oom.fuse_cancel _ _ _ _ _ _ q273 q238 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q275 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.ofNat 0) (Int.ofNat 66) (Int.negSucc 65) rfl
                                                             have q276 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 64))
                                                             have q277 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 64) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 64)) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (shield_eq 64)))
                                                             have q278 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.V (shield 64)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.negSucc 63) (Int.ofNat 64) (Int.ofNat 0) rfl
                                                             have q280 := Oom.fuse_pos _ _ _ _ _ _ q279 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q277
                                                             have q281 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.V (shield 64)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q282 := Oom.fuse_cancel _ _ _ _ _ _ q281 (Oom.L (2 ^ shield 64)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.ofNat 0) (Int.ofNat 64) (Int.negSucc 63) (@Eq.refl ℤ (Int.negSucc 63))
                                                             have q284 := Oom.fuse_neg _ _ _ _ _ _ q283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q280
                                                             have q285 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 64)) (Oom.dot (Int.ofNat 1) (Oom.V
                                                               (shield 64)) Oom.dotZ)))) _ q276 q284
                                                             have q286 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.L (2 ^ shield 64)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.negSucc 63) (Int.ofNat 64) (Int.ofNat 0) rfl
                                                             have q288 := Oom.fuse_pos _ _ _ _ _ _ q287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q285)
                                                             have q289 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q205))
                                                             have q290 := Oom.fuse_left _ _ _ _ _ _ q222 q22 (Int.negSucc 10007) (Int.negSucc 10007) rfl
                                                             have q291 := Oom.fuse_left _ _ _ _ _ _ q290 q24 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                             have q292 := Oom.fuse_left _ _ _ _ _ _ q291 q26 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q293 := Oom.fuse_left _ _ _ _ _ _ q292 q28 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q294 := Oom.fuse_cancel _ _ _ _ _ _ q293 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q295 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q296 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
                                                             have q297 := Oom.fuse_left _ _ _ _ _ _ q296 q20 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                             have q298 := Oom.fuse_left _ _ _ _ _ _ q297 q22 (Int.negSucc 10007) (Int.negSucc 10007) rfl
                                                             have q299 := Oom.fuse_both _ _ _ _ _ _ q298 q24 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                                                             have q300 := Oom.fuse_cancel _ _ _ _ _ _ q299 q26 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
                                                             have q301 := Oom.fuse_both _ _ _ _ _ _ q300 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q302 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990) (Int.ofNat 1)
                                                             have q303 := Oom.fuse_left _ _ _ _ _ _ q302 q20 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                             have q304 := Oom.fuse_both _ _ _ _ _ _ q303 q22 (Int.negSucc 10007) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000010007) rfl
                                                             have q305 := Oom.fuse_cancel _ _ _ _ _ _ q304 q24 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q306 := Oom.fuse_both _ _ _ _ _ _ q305 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q307 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010008) (Int.ofNat 1)
                                                             have q308 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010007999999999999999995)
                                                             have q309 := Oom.fuse_both _ _ _ _ _ _ q307 q20 (Int.ofNat 4) (Int.negSucc 999999999999999999)
                                                               (Int.negSucc 1000000000000000000999999999999999990000000000000010007999999999999999995) q308
                                                             have q310 := Oom.fuse_cancel _ _ _ _ _ _ q309 q22 (Int.negSucc 1000000000000000000999999999999999990000000000000010007) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q311 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q312 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010007999999999999999996) (Int.ofNat 1)
                                                             have q313 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010007999999999999999995999999999999999999)
                                                             have q314 := Oom.fuse_right _ _ _ _ _ _ q312 (Oom.V c.dS) (Int.negSucc 999999999999999999)
                                                               (Int.negSucc 1000000000000000000999999999999999990000000000000010007999999999999999995999999999999999999) q313
                                                             have q315 := Oom.fuse_cancel _ _ _ _ _ _ q314 q20 (Int.negSucc 1000000000000000000999999999999999990000000000000010007999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q316 := Oom.fuse_both _ _ _ _ _ _ q315 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q317 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010007999999999999999996000000000000000000) (Int.ofNat 1)
                                                             have q318 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010007999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             have q319 := Oom.fuse_right _ _ _ _ _ _ q317 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 1000000000000000000999999999999999990000000000000010007999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q318
                                                             have q320 := Oom.fuse_cancel _ _ _ _ _ _ q319 (Oom.V c.dS) (Int.negSucc 1000000000000000000999999999999999990000000000000010007999999999999999995999999999999999999) (Int.ofNat 1)
                                                               (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q321 := Oom.fuse_both _ _ _ _ _ _ q320 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q322 := Oom.fuse_nil (Int.ofNat 1)
                                                               (Int.ofNat 1000000000000000000999999999999999990000000000000010007999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 1000000000000000000999999999999999990000000000000010007999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 (Oom.V c.M)
                                                               (Int.negSucc 1000000000000000000999999999999999990000000000000010007999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                               (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q324 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010007999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             have q325 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q324
                                                             have q326 := Oom.fuse_pos _ _ _ _ _ _ q325 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q327 := Oom.fuse_pos _ _ _ _ _ _ q321 rfl rfl rfl true _ q326 q134
                                                             have q328 := Oom.fuse_pos _ _ _ _ _ _ q316 rfl rfl rfl true _ q327 q149
                                                             have q329 := Oom.fuse_pos _ _ _ _ _ _ q311 rfl rfl rfl true _ q328 q164
                                                             have q332 := fun (q330 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q24 (Oom.dot (Int.negSucc 0) (Oom.V
                                                               (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q24 _ _ rfl) q330)
                                                             have q333 := Oom.fuse_right _ _ _ _ _ _ q19 q22 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                             have q334 := Oom.fuse_left _ _ _ _ _ _ q333 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q335 := Oom.fuse_cancel _ _ _ _ _ _ q334 q24 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q337 := Oom.fuse_cancel _ _ _ _ _ _ q60 q22 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                             have q338 := Oom.fuse_cancel _ _ _ _ _ _ q337 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q339 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q340 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot
                                                               (Int.negSucc 999999999999999999) q22 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                             have q341 := Oom.fuse_pos _ _ _ _ _ _ q339 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q340
                                                             have q342 := Oom.fuse_neg _ _ _ _ _ _ q336 rfl rfl rfl false false q341
                                                             have q343 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q332 q342)
                                                             have q344 := Oom.fuse_pos _ _ _ _ _ _ q306 rfl rfl rfl true _ q329 q343
                                                             have q347 := fun (q345 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q26 (Oom.dot (Int.negSucc 0) (Oom.V
                                                               (shield 1000000000000000000 * c.dJ)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q26 _ _ rfl) q345)
                                                             have q348 := Oom.fuse_right _ _ _ _ _ _ q19 q24 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                             have q349 := Oom.fuse_left _ _ _ _ _ _ q348 (Oom.V (shield 1000000000000000000 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q350 := Oom.fuse_cancel _ _ _ _ _ _ q349 q26 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q351 := Oom.fuse_both _ _ _ _ _ _ q350 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q352 := Oom.fuse_cancel _ _ _ _ _ _ q60 q24 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                             have q353 := Oom.fuse_cancel _ _ _ _ _ _ q352 (Oom.V (shield 1000000000000000000 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q355 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dJ)) (Oom.dot
                                                               (Int.negSucc 999999999999999999) q24 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                             have q356 := Oom.fuse_pos _ _ _ _ _ _ q354 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q355
                                                             have q357 := Oom.fuse_neg _ _ _ _ _ _ q351 rfl rfl rfl false false q356
                                                             have q358 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q347 q357)
                                                             have q359 := Oom.fuse_pos _ _ _ _ _ _ q301 rfl rfl rfl true _ q344 q358
                                                             have q362 := fun (q360 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q28 (Oom.dot (Int.negSucc 0) (Oom.V
                                                               (shield 1000000000000000000 * c.dT)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.h_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q28 _ _ rfl) q360)
                                                             have q363 := Oom.fuse_right _ _ _ _ _ _ q19 q26 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                             have q364 := Oom.fuse_left _ _ _ _ _ _ q363 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q365 := Oom.fuse_cancel _ _ _ _ _ _ q364 q28 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q366 := Oom.fuse_both _ _ _ _ _ _ q365 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q367 := Oom.fuse_cancel _ _ _ _ _ _ q60 q26 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                             have q368 := Oom.fuse_cancel _ _ _ _ _ _ q367 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q369 := Oom.fuse_both _ _ _ _ _ _ q368 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q370 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dT)) (Oom.dot
                                                               (Int.negSucc 999999999999999999) q26 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                             have q371 := Oom.fuse_pos _ _ _ _ _ _ q369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q370
                                                             have q372 := Oom.fuse_neg _ _ _ _ _ _ q366 rfl rfl rfl false false q371
                                                             have q373 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q362 q372)
                                                             have q374 := Oom.fuse_both _ _ _ _ _ _ q291 q26 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                                                             have q375 := Oom.fuse_cancel _ _ _ _ _ _ q374 q28 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q376 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q377 := Oom.fuse_pos _ _ _ _ _ _ q376 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q359 q373
                                                             have q378 := Oom.fuse_pos _ _ _ _ _ _ q295 rfl rfl rfl true _ q377 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                                                             have q379 := Oom.fuse_left _ _ _ _ _ _ q271 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q380 := Oom.fuse_cancel _ _ _ _ _ _ q379 q264 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q382 := Oom.fuse_neg _ _ _ _ _ _ q381 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q378
                                                             have q383 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
                                                             have q384 := Oom.fuse_nil (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 1)
                                                             have q385 := Oom.fuse_left _ _ _ _ _ _ q384 q20 (Int.ofNat 4) (Int.ofNat 8) rfl
                                                             have q386 := Oom.fuse_left _ _ _ _ _ _ q385 q22 (Int.negSucc 10007) (Int.negSucc 20015) rfl
                                                             have q387 := Oom.fuse_left _ _ _ _ _ _ q386 q24 (Int.ofNat 10) (Int.ofNat 20) rfl
                                                             have q388 := Oom.fuse_left _ _ _ _ _ _ q387 q26 (Int.negSucc 0) (Int.negSucc 1) rfl
                                                             have q389 := Oom.fuse_both _ _ _ _ _ _ q388 q28 (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             let q390 := Oom.L q3
                                                             have q391 := Oom.fuse_cancel _ _ _ _ _ _ q389 q390 (Int.ofNat 1) (Int.negSucc 1) rfl
                                                             have q392 := Oom.fuse_both _ _ _ _ _ _ q391 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q393 := Oom.fuse_left _ _ _ _ _ _ q35 q20 (Int.ofNat 8) (Int.ofNat 4) rfl
                                                             have q394 := Oom.fuse_left _ _ _ _ _ _ q393 q22 (Int.negSucc 20015) (Int.negSucc 10007) rfl
                                                             have q395 := Oom.fuse_left _ _ _ _ _ _ q394 q24 (Int.ofNat 20) (Int.ofNat 10) rfl
                                                             have q396 := Oom.fuse_both _ _ _ _ _ _ q395 q26 (Int.negSucc 1) (Int.negSucc 999999999999999999) (Int.negSucc 500000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000001))
                                                             have q397 := Oom.fuse_cancel _ _ _ _ _ _ q396 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q398 := Oom.fuse_both _ _ _ _ _ _ q397 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q399 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000001) (Int.ofNat 2)
                                                             have q400 := Oom.fuse_left _ _ _ _ _ _ q399 q20 (Int.ofNat 4) (Int.ofNat 2) rfl
                                                             have q401 := Oom.fuse_left _ _ _ _ _ _ q400 q22 (Int.negSucc 10007) (Int.negSucc 5003) rfl
                                                             have q402 := Oom.fuse_both _ _ _ _ _ _ q401 q24 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 250000000000000000499999999999999994) rfl
                                                             have q403 := Oom.fuse_cancel _ _ _ _ _ _ q402 q26 (Int.negSucc 500000000000000000) (Int.ofNat 1) rfl
                                                             have q404 := Oom.fuse_both _ _ _ _ _ _ q403 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q405 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000499999999999999995) (Int.ofNat 2)
                                                             have q406 := Oom.fuse_left _ _ _ _ _ _ q405 q20 (Int.ofNat 2) (Int.ofNat 1) rfl
                                                             have q407 := Oom.fuse_both _ _ _ _ _ _ q406 q22 (Int.negSucc 5003) (Int.negSucc 999999999999999999) (Int.negSucc 125000000000000000249999999999999997500000000000002501) rfl
                                                             have q408 := Oom.fuse_cancel _ _ _ _ _ _ q407 q24 (Int.negSucc 250000000000000000499999999999999994) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q409 := Oom.fuse_both _ _ _ _ _ _ q408 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q410 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 125000000000000000249999999999999997500000000000002502)
                                                               (Int.ofNat 125000000000000000249999999999999997500000000000002501999999999999999999)
                                                             have q411 := @Eq.refl ℤ (Int.negSucc 125000000000000000249999999999999997500000000000002501999999999999999998)
                                                             have q412 := Oom.fuse_both _ _ _ _ _ _ q410 q20 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q411
                                                             have q413 := Oom.fuse_cancel _ _ _ _ _ _ q412 q22 (Int.negSucc 125000000000000000249999999999999997500000000000002501) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q414 := Oom.fuse_both _ _ _ _ _ _ q413 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q415 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
                                                             have q416 := Oom.fuse_right _ _ _ _ _ _ q415 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                             have q417 := Oom.fuse_cancel _ _ _ _ _ _ q416 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q419 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                             have q420 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                             have q421 := Oom.fuse_right _ _ _ _ _ _ q419 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q420
                                                             have q422 := Oom.fuse_cancel _ _ _ _ _ _ q421 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q423 := Oom.fuse_both _ _ _ _ _ _ q422 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q424 := Oom.fuse_pos _ _ _ _ _ _ q423 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q415 _ _ _ (@Eq.refl ℤ
                                                               (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 999999999999999999))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true
                                                               (Int.negSucc 0) rfl) q68) q134
                                                             have q425 := Oom.fuse_pos _ _ _ _ _ _ q418 rfl rfl rfl true _ q424 q149
                                                             have q426 := Oom.fuse_pos _ _ _ _ _ _ q414 rfl rfl rfl true _ q425 q164
                                                             have q427 := Oom.fuse_pos _ _ _ _ _ _ q409 rfl rfl rfl true _ q426 q343
                                                             have q428 := Oom.fuse_pos _ _ _ _ _ _ q404 rfl rfl rfl true _ q427 q358
                                                             have q429 := Oom.fuse_pos _ _ _ _ _ _ q398 rfl rfl rfl true _ q428 q373
                                                             have q430 := Oom.fuse_nil (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1)
                                                             have q431 := Oom.fuse_right _ _ _ _ _ _ q430 q28 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             let q432 := Oom.V (c.h / 2)
                                                             have q433 := Oom.fuse_left _ _ _ _ _ _ q431 q432 (Int.ofNat 1) (Int.ofNat 2) rfl
                                                             have q434 := Oom.fuse_cancel _ _ _ _ _ _ q433 q390 (Int.negSucc 0) (Int.negSucc 1) rfl
                                                             have q435 := Oom.fuse_both _ _ _ _ _ _ q434 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q436 := Oom.fuse_nil (Int.ofNat 2) (Int.ofNat 2) (Int.ofNat 1)
                                                             have q437 := Oom.fuse_cancel _ _ _ _ _ _ q436 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q438 := Oom.fuse_cancel _ _ _ _ _ _ q437 q432 (Int.ofNat 2) (Int.negSucc 1) rfl
                                                             have q439 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q440 := Oom.fuse_pos _ _ _ _ _ _ q439 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_div_up _ _ _ rfl 2 rfl (@Eq.refl Bool true)))
                                                             have q441 := Oom.fuse_neg _ _ _ _ _ _ q435 rfl rfl rfl false false q440
                                                             have q442 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q390 (Oom.dot (Int.ofNat 1) q432 Oom.dotZ)))) _
                                                               (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q3)) q441
                                                             have q443 := Oom.fuse_pos _ _ _ _ _ _ q392 rfl rfl rfl true _ q429 (Oom.FM.Forward.toHolds _ _ q442)
                                                             let q444 := Oom.L q4
                                                             have q445 := Oom.fuse_left _ _ _ _ _ _ q271 q390 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q446 := Oom.fuse_cancel _ _ _ _ _ _ q445 q444 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q447 := Oom.fuse_both _ _ _ _ _ _ q446 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q448 := Oom.fuse_neg _ _ _ _ _ _ q447 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q443
                                                             let q450 := c.E / c.H
                                                             let q451 := c.p ^ 8
                                                             let q452 := q450 * q451
                                                             let q453 := Oom.L q452
                                                             let q454 := Oom.L q451
                                                             let q455 := Oom.L q450
                                                             have q458 := fun (q449 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q453 (Oom.dot (Int.ofNat 1) q454 (Oom.dot (Int.ofNat 1) q455 Oom.dotZ)))))
                                                               (q456 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q453 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q452))
                                                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q453 _ _ _ (@Oom.Order.step _ _ q455 q454 _ _ rfl) rfl) q449) q456
                                                             have q459 := Oom.fuse_left _ _ _ _ _ _ q271 q455 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q460 := Oom.fuse_left _ _ _ _ _ _ q459 q454 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q461 := Oom.fuse_cancel _ _ _ _ _ _ q460 q453 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q462 := Oom.fuse_both _ _ _ _ _ _ q461 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q463 := Oom.fuse_both _ _ _ _ _ _ q222 q22 (Int.negSucc 10007) (Int.ofNat 8) (Int.negSucc 9999) rfl
                                                             have q464 := Oom.fuse_left _ _ _ _ _ _ q463 q24 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                             have q465 := Oom.fuse_left _ _ _ _ _ _ q464 q26 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q466 := Oom.fuse_left _ _ _ _ _ _ q465 q28 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q467 := Oom.fuse_left _ _ _ _ _ _ q466 q455 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q468 := Oom.fuse_cancel _ _ _ _ _ _ q467 q454 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q469 := Oom.fuse_both _ _ _ _ _ _ q468 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q470 := Oom.fuse_cancel _ _ _ _ _ _ q175 q22 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                             have q471 := Oom.fuse_cancel _ _ _ _ _ _ q470 q24 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                             have q472 := Oom.fuse_cancel _ _ _ _ _ _ q471 q26 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q473 := Oom.fuse_cancel _ _ _ _ _ _ q472 q28 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q474 := Oom.fuse_cancel _ _ _ _ _ _ q473 q455 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q475 := Oom.fuse_both _ _ _ _ _ _ q474 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             let q477 := Oom.L c.H
                                                             let q478 := Oom.L c.E
                                                             let q480 := Oom.dot (Int.negSucc 0) q455 Oom.dotZ
                                                             let q481 := Oom.dot (Int.negSucc 0) Oom.dotU q480
                                                             have q483 := fun (q476 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q455 (Oom.dot (Int.negSucc 0) q477 (Oom.dot (Int.ofNat 1) q478 Oom.dotZ)))))
                                                               (q479 : Oom.Miss false q481) => And.left (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ q450)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q455 _ _ _
                                                               (@Oom.Order.step _ _ q478 q477 _ _ rfl) rfl) q476) q479
                                                             have q484 := Oom.fuse_right _ _ _ _ _ _ q21 q22 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                             have q485 := Oom.fuse_right _ _ _ _ _ _ q484 q24 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                             have q486 := Oom.fuse_right _ _ _ _ _ _ q485 q26 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q487 := Oom.fuse_right _ _ _ _ _ _ q486 q28 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q488 := Oom.fuse_left _ _ _ _ _ _ q487 q478 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q489 := Oom.fuse_left _ _ _ _ _ _ q488 q477 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q490 := Oom.fuse_cancel _ _ _ _ _ _ q489 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q491 := Oom.fuse_both _ _ _ _ _ _ q490 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q492 := Oom.fuse_left _ _ _ _ _ _ q222 q22 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                             have q493 := Oom.fuse_cancel _ _ _ _ _ _ q492 q24 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                             have q494 := Oom.fuse_left _ _ _ _ _ _ q493 q26 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q495 := Oom.fuse_left _ _ _ _ _ _ q494 q28 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q496 := Oom.fuse_left _ _ _ _ _ _ q495 q478 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q497 := Oom.fuse_cancel _ _ _ _ _ _ q496 q477 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q498 := Oom.fuse_both _ _ _ _ _ _ q497 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q499 := Oom.fuse_cancel _ _ _ _ _ _ q470 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q500 := Oom.fuse_cancel _ _ _ _ _ _ q499 q28 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q501 := Oom.fuse_cancel _ _ _ _ _ _ q500 q478 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q502 := Oom.fuse_both _ _ _ _ _ _ q501 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q503 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.E_eq c))
                                                             let q504 := Oom.L (c.T * c.P)
                                                             have q505 := Oom.fuse_right _ _ _ _ _ _ q484 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q506 := Oom.fuse_right _ _ _ _ _ _ q505 q28 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q507 := Oom.fuse_left _ _ _ _ _ _ q506 q504 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q508 := Oom.fuse_cancel _ _ _ _ _ _ q507 q478 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q509 := Oom.fuse_both _ _ _ _ _ _ q508 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             let q511 := Oom.L c.P
                                                             let q512 := Oom.L c.T
                                                             let q514 := Oom.dot (Int.negSucc 0) q504 Oom.dotZ
                                                             have q515 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.T * c.P))
                                                             have q517 := fun (q510 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q504 (Oom.dot (Int.ofNat 1) q511 (Oom.dot (Int.ofNat 1) q512 Oom.dotZ)))))
                                                               (q513 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q514)) => And.left q515 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q504 _ _ _
                                                               (@Oom.Order.step _ _ q512 q511 _ _ rfl) rfl) q510) q513
                                                             have q518 := Oom.fuse_left _ _ _ _ _ _ q505 q512 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q519 := Oom.fuse_right _ _ _ _ _ _ q518 q28 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q520 := Oom.fuse_left _ _ _ _ _ _ q519 q511 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q521 := Oom.fuse_cancel _ _ _ _ _ _ q520 q504 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q522 := Oom.fuse_both _ _ _ _ _ _ q521 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q523 := Oom.fuse_left _ _ _ _ _ _ q470 q26 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q524 := Oom.fuse_left _ _ _ _ _ _ q523 q512 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q525 := Oom.fuse_cancel _ _ _ _ _ _ q524 q28 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q526 := Oom.fuse_cancel _ _ _ _ _ _ q525 q511 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q527 := Oom.fuse_both _ _ _ _ _ _ q526 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q528 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
                                                             have q529 := Oom.fuse_right _ _ _ _ _ _ q19 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             let q530 := 2 ^ c.dT
                                                             have q531 := Oom.fuse_left _ _ _ _ _ _ q529 (Oom.L q530) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q532 := Oom.fuse_cancel _ _ _ _ _ _ q531 q512 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q533 := Oom.fuse_both _ _ _ _ _ _ q532 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q534 := Oom.fuse_cancel _ _ _ _ _ _ q60 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q535 := Oom.fuse_cancel _ _ _ _ _ _ q534 (Oom.L q530) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q536 := Oom.fuse_both _ _ _ _ _ _ q535 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q537 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q530) (Oom.dot (Int.ofNat 1) q26 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _
                                                               (@Eq.refl ℕ q530))
                                                             have q538 := Oom.fuse_pos _ _ _ _ _ _ q536 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q537
                                                             have q539 := Oom.fuse_neg _ _ _ _ _ _ q533 rfl rfl rfl false false q538
                                                             have q540 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q512 (Oom.dot (Int.ofNat 1) (Oom.L q530) Oom.dotZ)))) _ q528 q539
                                                             have q541 := Oom.fuse_cancel _ _ _ _ _ _ q534 q512 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q542 := Oom.fuse_both _ _ _ _ _ _ q541 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q543 := Oom.fuse_pos _ _ _ _ _ _ q542 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q540)
                                                             let q544 := 2 ^ c.h
                                                             let q545 := q544 * c.h
                                                             let q546 := q545 / c.s ^ 4
                                                             let q547 := Oom.L q546
                                                             have q548 := Oom.fuse_right _ _ _ _ _ _ q484 q28 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q549 := Oom.fuse_left _ _ _ _ _ _ q548 q547 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q550 := Oom.fuse_cancel _ _ _ _ _ _ q549 q511 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q551 := Oom.fuse_both _ _ _ _ _ _ q550 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             let q553 := Oom.L (c.s ^ 4)
                                                             let q554 := Oom.L q545
                                                             let q556 := Oom.dot (Int.negSucc 0) q547 Oom.dotZ
                                                             have q558 := fun (q552 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q547 (Oom.dot (Int.negSucc 0) q553 (Oom.dot (Int.ofNat 1) q554 Oom.dotZ)))))
                                                               (q555 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q556)) => And.left (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ q546)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q547 _ _ _
                                                               (@Oom.Order.step _ _ q554 q553 _ _ rfl) rfl) q552) q555
                                                             have q559 := Oom.fuse_left _ _ _ _ _ _ q548 q554 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q560 := Oom.fuse_left _ _ _ _ _ _ q559 q553 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q561 := Oom.fuse_cancel _ _ _ _ _ _ q560 q547 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q562 := Oom.fuse_both _ _ _ _ _ _ q561 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q563 := Oom.fuse_left _ _ _ _ _ _ q175 q22 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                             have q564 := Oom.fuse_left _ _ _ _ _ _ q563 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q565 := Oom.fuse_left _ _ _ _ _ _ q564 q554 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q566 := Oom.fuse_cancel _ _ _ _ _ _ q565 q553 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q567 := Oom.fuse_both _ _ _ _ _ _ q566 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q568 := Oom.fuse_cancel _ _ _ _ _ _ q60 q22 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                             have q569 := Oom.fuse_cancel _ _ _ _ _ _ q568 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q570 := Oom.fuse_cancel _ _ _ _ _ _ q569 q554 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q571 := Oom.fuse_both _ _ _ _ _ _ q570 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             let q573 := Oom.L c.h
                                                             let q575 := Oom.dot (Int.negSucc 0) q554 Oom.dotZ
                                                             have q577 := fun (q572 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q554 (Oom.dot (Int.ofNat 1) q573 (Oom.dot (Int.ofNat 1) (Oom.L q544) Oom.dotZ)))))
                                                               (q574 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q575)) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q545)) (@Oom.Order.restore _ _ _ _
                                                               (@Oom.Order.ins _ q554 _ _ _ (@Oom.Order.step _ _ _ q573 _ _ rfl) rfl) q572) q574
                                                             have q578 := Oom.fuse_right _ _ _ _ _ _ q19 q22 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                             have q579 := Oom.fuse_right _ _ _ _ _ _ q578 q28 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q580 := Oom.fuse_left _ _ _ _ _ _ q579 (Oom.L q544) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q581 := Oom.fuse_left _ _ _ _ _ _ q580 q573 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q582 := Oom.fuse_cancel _ _ _ _ _ _ q581 q554 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q583 := Oom.fuse_both _ _ _ _ _ _ q582 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q584 := Oom.fuse_left _ _ _ _ _ _ q568 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q585 := Oom.fuse_left _ _ _ _ _ _ q584 (Oom.L q544) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q586 := Oom.fuse_cancel _ _ _ _ _ _ q585 q573 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q587 := Oom.fuse_both _ _ _ _ _ _ q586 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q588 := Oom.fuse_cancel _ _ _ _ _ _ q60 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q589 := Oom.fuse_cancel _ _ _ _ _ _ q588 (Oom.L q544) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q590 := Oom.fuse_both _ _ _ _ _ _ q589 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q591 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q544) (Oom.dot (Int.ofNat 1) q28 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _
                                                               (@Eq.refl ℕ q544))
                                                             have q592 := Oom.fuse_pos _ _ _ _ _ _ q590 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q591
                                                             have q593 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.h_eq c))
                                                             have q594 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                                             have q595 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                                                             have q596 := Oom.fuse_right _ _ _ _ _ _ q595 q22 (Int.ofNat 10000) (Int.negSucc 0) rfl
                                                             let q597 := Oom.L c.p
                                                             have q598 := Oom.fuse_left _ _ _ _ _ _ q596 q597 (Int.ofNat 10000) (Int.ofNat 1) rfl
                                                             let q599 := Oom.L (c.p ^ shield 10000)
                                                             have q600 := Oom.fuse_cancel _ _ _ _ _ _ q598 q599 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q601 := Oom.fuse_both _ _ _ _ _ _ q600 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q602 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                                             have q603 := Oom.fuse_right _ _ _ _ _ _ q19 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q604 := Oom.fuse_left _ _ _ _ _ _ q603 (Oom.L (2 ^ c.dp)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q605 := Oom.fuse_cancel _ _ _ _ _ _ q604 q597 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q606 := Oom.fuse_both _ _ _ _ _ _ q605 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q607 := Oom.fuse_cancel _ _ _ _ _ _ q60 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q608 := Oom.fuse_cancel _ _ _ _ _ _ q607 (Oom.L (2 ^ c.dp)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q609 := Oom.fuse_both _ _ _ _ _ _ q608 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q610 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q22 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _
                                                               (@Eq.refl ℕ (2 ^ c.dp)))
                                                             have q611 := Oom.fuse_pos _ _ _ _ _ _ q609 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q610
                                                             have q612 := Oom.fuse_neg _ _ _ _ _ _ q606 rfl rfl rfl false false q611
                                                             have q613 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q597 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ)))) _ q602 q612
                                                             have q614 := Oom.fuse_cancel _ _ _ _ _ _ q607 q597 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q615 := Oom.fuse_both _ _ _ _ _ _ q614 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q616 := Oom.fuse_pos _ _ _ _ _ _ q615 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q613)
                                                             have q617 := Oom.fuse_neg _ _ _ _ _ _ q601 rfl rfl rfl false false q616
                                                             have q618 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                                                             have q619 := Oom.fuse_right _ _ _ _ _ _ q618 q20 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                                                             have q620 := Oom.fuse_cancel _ _ _ _ _ _ q619 q22 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                                             have q621 := Oom.fuse_both _ _ _ _ _ _ q620 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q622 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
                                                             have q623 := Oom.fuse_right _ _ _ _ _ _ q622 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999) rfl
                                                             have q624 := Oom.fuse_cancel _ _ _ _ _ _ q623 q20 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
                                                             have q625 := Oom.fuse_both _ _ _ _ _ _ q624 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q626 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000) (Int.ofNat 1)
                                                             have q627 := Oom.fuse_right _ _ _ _ _ _ q626 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                             have q628 := Oom.fuse_cancel _ _ _ _ _ _ q627 (Oom.V c.dS) (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q629 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q630 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q631 := Oom.fuse_cancel _ _ _ _ _ _ q630 (Oom.V c.M) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                               (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q632 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             have q633 := Oom.fuse_both _ _ _ _ _ _ q631 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q632
                                                             have q634 := Oom.fuse_pos _ _ _ _ _ _ q633 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q635 := Oom.fuse_pos _ _ _ _ _ _ q629 rfl rfl rfl true _ q634 q134
                                                             have q636 := Oom.fuse_pos _ _ _ _ _ _ q625 rfl rfl rfl true _ q635 q149
                                                             have q637 := Oom.fuse_pos _ _ _ _ _ _ q621 rfl rfl rfl true _ q636 q164
                                                             have q638 := Oom.fuse_cancel _ _ _ _ _ _ q578 q599 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q639 := Oom.fuse_both _ _ _ _ _ _ q638 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q640 := Oom.fuse_neg _ _ _ _ _ _ q639 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q637
                                                             let q641 := Oom.dot (Int.negSucc 0) q599 Oom.dotZ
                                                             have q642 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q599 (Oom.dot (Int.ofNat 10000) q597 Oom.dotZ)))) (Oom.Miss false
                                                               (Oom.dot (Int.negSucc 0) Oom.dotU q641)) _ q594 q617 q640
                                                             have q643 := Oom.fuse_cancel _ _ _ _ _ _ q568 q599 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q644 := Oom.fuse_both _ _ _ _ _ _ q643 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q645 := Oom.fuse_pos _ _ _ _ _ _ q644 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q642)
                                                             have q646 := Oom.fuse_left _ _ _ _ _ _ q578 q599 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q647 := Oom.fuse_cancel _ _ _ _ _ _ q646 q573 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q648 := Oom.fuse_both _ _ _ _ _ _ q647 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q649 := Oom.fuse_neg _ _ _ _ _ _ q648 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q645
                                                             have q650 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q573 (Oom.dot (Int.ofNat 1) q599 Oom.dotZ)))) _ q593 q649
                                                             have q651 := Oom.fuse_pos _ _ _ _ _ _ q587 rfl rfl rfl true _ q592 (Oom.FM.Forward.toHolds _ _ q650)
                                                             have q652 := Oom.fuse_neg _ _ _ _ _ _ q583 rfl rfl rfl false false q651
                                                             have q653 := Oom.fuse_left _ _ _ _ _ _ q60 q22 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                             have q654 := Oom.fuse_right _ _ _ _ _ _ q653 q26 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                             have q655 := Oom.fuse_cancel _ _ _ _ _ _ q654 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q656 := Oom.fuse_both _ _ _ _ _ _ q655 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q657 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                                                             have q658 := Oom.fuse_left _ _ _ _ _ _ q657 q22 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                             have q659 := Oom.fuse_right _ _ _ _ _ _ q658 q24 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                             have q660 := Oom.fuse_cancel _ _ _ _ _ _ q659 q26 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                                             have q661 := Oom.fuse_both _ _ _ _ _ _ q660 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q662 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                                                             have q663 := Oom.fuse_both _ _ _ _ _ _ q662 q22 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                                             have q664 := Oom.fuse_cancel _ _ _ _ _ _ q663 q24 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q665 := Oom.fuse_both _ _ _ _ _ _ q664 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q666 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                                                             have q667 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999)
                                                             have q668 := Oom.fuse_right _ _ _ _ _ _ q666 q20 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q667
                                                             have q669 := Oom.fuse_cancel _ _ _ _ _ _ q668 q22 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q670 := Oom.fuse_both _ _ _ _ _ _ q669 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q671 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000) (Int.ofNat 1)
                                                             have q672 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999)
                                                             have q673 := Oom.fuse_right _ _ _ _ _ _ q671 (Oom.V c.dS) (Int.negSucc 999999999999999999)
                                                               (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999) q672
                                                             have q674 := Oom.fuse_cancel _ _ _ _ _ _ q673 q20 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q675 := Oom.fuse_both _ _ _ _ _ _ q674 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q676 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000) (Int.ofNat 1)
                                                             have q677 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             have q678 := Oom.fuse_right _ _ _ _ _ _ q676 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q677
                                                             have q679 := Oom.fuse_cancel _ _ _ _ _ _ q678 (Oom.V c.dS) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999) (Int.ofNat 1)
                                                               (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q680 := Oom.fuse_both _ _ _ _ _ _ q679 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q681 := Oom.fuse_nil (Int.ofNat 1)
                                                               (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q682 := Oom.fuse_cancel _ _ _ _ _ _ q681 (Oom.V c.M)
                                                               (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                               (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q683 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             have q684 := Oom.fuse_both _ _ _ _ _ _ q682 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q683
                                                             have q685 := Oom.fuse_pos _ _ _ _ _ _ q684 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q686 := Oom.fuse_pos _ _ _ _ _ _ q680 rfl rfl rfl true _ q685 q134
                                                             have q687 := Oom.fuse_pos _ _ _ _ _ _ q675 rfl rfl rfl true _ q686 q149
                                                             have q688 := Oom.fuse_pos _ _ _ _ _ _ q670 rfl rfl rfl true _ q687 q164
                                                             have q689 := Oom.fuse_pos _ _ _ _ _ _ q665 rfl rfl rfl true _ q688 q343
                                                             have q690 := Oom.fuse_pos _ _ _ _ _ _ q661 rfl rfl rfl true _ q689 q358
                                                             have q691 := Oom.fuse_pos _ _ _ _ _ _ q656 rfl rfl rfl true _ q690 q373
                                                             have q692 := Oom.fuse_cancel _ _ _ _ _ _ q579 q554 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q693 := Oom.fuse_both _ _ _ _ _ _ q692 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q694 := Oom.fuse_neg _ _ _ _ _ _ q693 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q691
                                                             have q695 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q577 q652 q694)
                                                             have q696 := Oom.fuse_pos _ _ _ _ _ _ q571 rfl rfl rfl true _ Oom.miss_zero q695
                                                             have q697 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                             have q698 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                                                             have q699 := Oom.fuse_right _ _ _ _ _ _ q698 q20 (Int.negSucc 3) (Int.ofNat 1) rfl
                                                             have q700 := Oom.fuse_left _ _ _ _ _ _ q699 (Oom.L c.s) (Int.negSucc 3) (Int.negSucc 0) rfl
                                                             have q701 := Oom.fuse_cancel _ _ _ _ _ _ q700 q553 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q702 := Oom.fuse_both _ _ _ _ _ _ q701 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q705 := fun (q703 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.s) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) Oom.dotZ)))) =>
                                                               Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q703)
                                                             have q706 := Oom.fuse_right _ _ _ _ _ _ q19 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q707 := Oom.fuse_left _ _ _ _ _ _ q706 (Oom.L (2 ^ c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q708 := Oom.fuse_cancel _ _ _ _ _ _ q707 (Oom.L c.s) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q709 := Oom.fuse_both _ _ _ _ _ _ q708 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q710 := Oom.fuse_cancel _ _ _ _ _ _ q60 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q711 := Oom.fuse_cancel _ _ _ _ _ _ q710 (Oom.L (2 ^ c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q712 := Oom.fuse_both _ _ _ _ _ _ q711 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q713 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) q20 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _
                                                               (@Eq.refl ℕ (2 ^ c.S)))
                                                             have q714 := Oom.fuse_pos _ _ _ _ _ _ q712 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q713
                                                             have q715 := Oom.fuse_neg _ _ _ _ _ _ q709 rfl rfl rfl false false q714
                                                             have q716 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q705 q715)
                                                             have q717 := Oom.fuse_cancel _ _ _ _ _ _ q710 (Oom.L c.s) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q718 := Oom.fuse_both _ _ _ _ _ _ q717 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q719 := Oom.fuse_pos _ _ _ _ _ _ q718 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q716
                                                             have q720 := Oom.fuse_neg _ _ _ _ _ _ q702 rfl rfl rfl false false q719
                                                             have q721 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q553 (Oom.dot (Int.negSucc 3) (Oom.L c.s) Oom.dotZ)))) _ q697 q720
                                                             have q722 := Oom.fuse_pos _ _ _ _ _ _ q567 rfl rfl rfl true _ q696 (Oom.FM.Forward.toHolds _ _ q721)
                                                             have q723 := Oom.fuse_neg _ _ _ _ _ _ q562 rfl rfl rfl false false q722
                                                             have q724 := Oom.fuse_left _ _ _ _ _ _ q657 q20 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                             have q725 := Oom.fuse_left _ _ _ _ _ _ q724 q22 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                             have q726 := Oom.fuse_right _ _ _ _ _ _ q725 q24 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                             have q727 := Oom.fuse_cancel _ _ _ _ _ _ q726 q26 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q728 := Oom.fuse_both _ _ _ _ _ _ q727 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q729 := Oom.fuse_left _ _ _ _ _ _ q662 q20 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                             have q730 := Oom.fuse_both _ _ _ _ _ _ q729 q22 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                                             have q731 := Oom.fuse_cancel _ _ _ _ _ _ q730 q24 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q732 := Oom.fuse_both _ _ _ _ _ _ q731 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q733 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                                                             have q734 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999)
                                                             have q735 := Oom.fuse_right _ _ _ _ _ _ q733 (Oom.V c.dS) (Int.negSucc 999999999999999999)
                                                               (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999) q734
                                                             have q736 := Oom.fuse_cancel _ _ _ _ _ _ q735 q20 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q737 := Oom.fuse_both _ _ _ _ _ _ q736 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q738 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000) (Int.ofNat 1)
                                                             have q739 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             have q740 := Oom.fuse_right _ _ _ _ _ _ q738 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q739
                                                             have q741 := Oom.fuse_cancel _ _ _ _ _ _ q740 (Oom.V c.dS) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999) (Int.ofNat 1)
                                                               (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q742 := Oom.fuse_both _ _ _ _ _ _ q741 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q743 := Oom.fuse_nil (Int.ofNat 1)
                                                               (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q744 := Oom.fuse_cancel _ _ _ _ _ _ q743 (Oom.V c.M)
                                                               (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                               (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q745 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             have q746 := Oom.fuse_both _ _ _ _ _ _ q744 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q745
                                                             have q747 := Oom.fuse_pos _ _ _ _ _ _ q746 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q748 := Oom.fuse_pos _ _ _ _ _ _ q742 rfl rfl rfl true _ q747 q134
                                                             have q749 := Oom.fuse_pos _ _ _ _ _ _ q737 rfl rfl rfl true _ q748 q149
                                                             have q750 := Oom.fuse_both _ _ _ _ _ _ q666 q20 (Int.ofNat 4) (Int.negSucc 999999999999999999)
                                                               (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
                                                             have q751 := Oom.fuse_cancel _ _ _ _ _ _ q750 q22 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q752 := Oom.fuse_both _ _ _ _ _ _ q751 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q753 := Oom.fuse_pos _ _ _ _ _ _ q752 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q749 q164
                                                             have q754 := Oom.fuse_pos _ _ _ _ _ _ q732 rfl rfl rfl true _ q753 q343
                                                             have q755 := Oom.fuse_pos _ _ _ _ _ _ q728 rfl rfl rfl true _ q754 q358
                                                             have q756 := Oom.fuse_right _ _ _ _ _ _ q492 q26 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                             have q757 := Oom.fuse_cancel _ _ _ _ _ _ q756 q28 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q758 := Oom.fuse_both _ _ _ _ _ _ q757 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q759 := Oom.fuse_pos _ _ _ _ _ _ q758 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q755 q373
                                                             have q760 := Oom.fuse_cancel _ _ _ _ _ _ q548 q547 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q761 := Oom.fuse_both _ _ _ _ _ _ q760 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q762 := Oom.fuse_neg _ _ _ _ _ _ q761 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q759
                                                             have q763 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q558 q723 q762)
                                                             have q764 := Oom.fuse_cancel _ _ _ _ _ _ q470 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q765 := Oom.fuse_cancel _ _ _ _ _ _ q764 q547 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q766 := Oom.fuse_both _ _ _ _ _ _ q765 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q767 := Oom.fuse_pos _ _ _ _ _ _ q766 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q763
                                                             have q768 := Oom.fuse_neg _ _ _ _ _ _ q551 rfl rfl rfl false false q767
                                                             have q769 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q511 (Oom.dot (Int.ofNat 1) q547 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                               (@Oom.eq_le _ _ (@Scale.P_eq c))) q768
                                                             have q770 := Oom.fuse_pos _ _ _ _ _ _ q527 rfl rfl rfl true _ q543 (Oom.FM.Forward.toHolds _ _ q769)
                                                             have q771 := Oom.fuse_neg _ _ _ _ _ _ q522 rfl rfl rfl false false q770
                                                             have q772 := Oom.fuse_left _ _ _ _ _ _ q297 q22 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                             have q773 := Oom.fuse_right _ _ _ _ _ _ q772 q24 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999) rfl
                                                             have q774 := Oom.fuse_cancel _ _ _ _ _ _ q773 q26 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q775 := Oom.fuse_both _ _ _ _ _ _ q774 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q776 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000) (Int.ofNat 1)
                                                             have q777 := Oom.fuse_left _ _ _ _ _ _ q776 q20 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                             have q778 := Oom.fuse_both _ _ _ _ _ _ q777 q22 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                                                             have q779 := Oom.fuse_cancel _ _ _ _ _ _ q778 q24 (Int.negSucc 1000000000000000000999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q780 := Oom.fuse_both _ _ _ _ _ _ q779 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q781 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000) (Int.ofNat 1)
                                                             have q782 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995)
                                                             have q783 := Oom.fuse_both _ _ _ _ _ _ q781 q20 (Int.ofNat 4) (Int.negSucc 999999999999999999)
                                                               (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q782
                                                             have q784 := Oom.fuse_cancel _ _ _ _ _ _ q783 q22 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q785 := Oom.fuse_both _ _ _ _ _ _ q784 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q786 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                                                             have q787 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999)
                                                             have q788 := Oom.fuse_right _ _ _ _ _ _ q786 (Oom.V c.dS) (Int.negSucc 999999999999999999)
                                                               (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999) q787
                                                             have q789 := Oom.fuse_cancel _ _ _ _ _ _ q788 q20 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q790 := Oom.fuse_both _ _ _ _ _ _ q789 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q791 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000) (Int.ofNat 1)
                                                             have q792 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             have q793 := Oom.fuse_right _ _ _ _ _ _ q791 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q792
                                                             have q794 := Oom.fuse_cancel _ _ _ _ _ _ q793 (Oom.V c.dS) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999) (Int.ofNat 1)
                                                               (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q795 := Oom.fuse_both _ _ _ _ _ _ q794 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q796 := Oom.fuse_nil (Int.ofNat 1)
                                                               (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q797 := Oom.fuse_cancel _ _ _ _ _ _ q796 (Oom.V c.M)
                                                               (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                               (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q798 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             have q799 := Oom.fuse_both _ _ _ _ _ _ q797 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q798
                                                             have q800 := Oom.fuse_pos _ _ _ _ _ _ q799 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q801 := Oom.fuse_pos _ _ _ _ _ _ q795 rfl rfl rfl true _ q800 q134
                                                             have q802 := Oom.fuse_pos _ _ _ _ _ _ q790 rfl rfl rfl true _ q801 q149
                                                             have q803 := Oom.fuse_pos _ _ _ _ _ _ q785 rfl rfl rfl true _ q802 q164
                                                             have q804 := Oom.fuse_pos _ _ _ _ _ _ q780 rfl rfl rfl true _ q803 q343
                                                             have q805 := Oom.fuse_pos _ _ _ _ _ _ q775 rfl rfl rfl true _ q804 q358
                                                             have q806 := Oom.fuse_both _ _ _ _ _ _ q492 q26 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                                                             have q807 := Oom.fuse_cancel _ _ _ _ _ _ q806 q28 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q808 := Oom.fuse_both _ _ _ _ _ _ q807 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q809 := Oom.fuse_pos _ _ _ _ _ _ q808 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q805 q373
                                                             have q810 := Oom.fuse_cancel _ _ _ _ _ _ q506 q504 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q811 := Oom.fuse_both _ _ _ _ _ _ q810 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q812 := Oom.fuse_neg _ _ _ _ _ _ q811 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q809
                                                             have q813 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q517 q771 q812)
                                                             have q814 := Oom.fuse_cancel _ _ _ _ _ _ q500 q504 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q815 := Oom.fuse_both _ _ _ _ _ _ q814 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q816 := Oom.fuse_pos _ _ _ _ _ _ q815 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q813
                                                             have q817 := Oom.fuse_neg _ _ _ _ _ _ q509 rfl rfl rfl false false q816
                                                             have q818 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q478 (Oom.dot (Int.ofNat 1) q504 Oom.dotZ)))) _ q503 q817
                                                             have q819 := Oom.fuse_pos _ _ _ _ _ _ q502 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q818)
                                                             let q821 := Oom.L (2 ^ c.dH)
                                                             have q823 := fun (q820 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q477 (Oom.dot (Int.negSucc 0) q821 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                               (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q821 q477 _ _ rfl) q820)
                                                             have q824 := Oom.fuse_right _ _ _ _ _ _ q19 q24 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                             have q825 := Oom.fuse_left _ _ _ _ _ _ q824 q821 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q826 := Oom.fuse_cancel _ _ _ _ _ _ q825 q477 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q827 := Oom.fuse_both _ _ _ _ _ _ q826 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q830 := fun (q828 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dH) (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) Oom.dotZ)))) =>
                                                               Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q828)
                                                             have q831 := Oom.fuse_cancel _ _ _ _ _ _ q60 q24 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                             have q832 := Oom.fuse_cancel _ _ _ _ _ _ q831 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q833 := Oom.fuse_both _ _ _ _ _ _ q832 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q834 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                             have q835 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (10 * c.dJ)) (Oom.dot (Int.negSucc 9) q24 Oom.dotZ))) q834
                                                             have q836 := Oom.fuse_pos _ _ _ _ _ _ q833 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q835
                                                             have q837 := Oom.fuse_left _ _ _ _ _ _ q824 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q838 := Oom.fuse_cancel _ _ _ _ _ _ q837 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q839 := Oom.fuse_both _ _ _ _ _ _ q838 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q840 := Oom.fuse_neg _ _ _ _ _ _ q839 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q836
                                                             have q841 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q830 q840)
                                                             have q842 := Oom.fuse_cancel _ _ _ _ _ _ q831 (Oom.V c.dH) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q843 := Oom.fuse_both _ _ _ _ _ _ q842 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q844 := Oom.fuse_pos _ _ _ _ _ _ q843 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q841
                                                             have q845 := Oom.fuse_left _ _ _ _ _ _ q824 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q846 := Oom.fuse_cancel _ _ _ _ _ _ q845 q821 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q847 := Oom.fuse_both _ _ _ _ _ _ q846 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q848 := Oom.fuse_neg _ _ _ _ _ _ q847 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q844
                                                             have q849 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q821 (Oom.dot (Int.negSucc 0) (Oom.V c.dH) Oom.dotZ)))) _
                                                               (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH))) q848
                                                             have q850 := Oom.fuse_cancel _ _ _ _ _ _ q831 q821 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q851 := Oom.fuse_both _ _ _ _ _ _ q850 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q852 := Oom.fuse_pos _ _ _ _ _ _ q851 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q849)
                                                             have q853 := Oom.fuse_neg _ _ _ _ _ _ q827 rfl rfl rfl false false q852
                                                             have q854 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q823 q853)
                                                             have q855 := Oom.fuse_pos _ _ _ _ _ _ q498 rfl rfl rfl true _ q819 q854
                                                             have q856 := Oom.fuse_neg _ _ _ _ _ _ q491 rfl rfl rfl false false q855
                                                             have q857 := Oom.fuse_left _ _ _ _ _ _ q492 q24 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                             have q858 := Oom.fuse_both _ _ _ _ _ _ q857 q26 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                                                             have q859 := Oom.fuse_cancel _ _ _ _ _ _ q858 q28 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q860 := Oom.fuse_both _ _ _ _ _ _ q859 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q861 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010000) (Int.ofNat 1)
                                                             have q862 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995)
                                                             have q863 := Oom.fuse_both _ _ _ _ _ _ q861 q20 (Int.ofNat 4) (Int.negSucc 999999999999999999)
                                                               (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995) q862
                                                             have q864 := Oom.fuse_cancel _ _ _ _ _ _ q863 q22 (Int.negSucc 1000000000000000000999999999999999990000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q865 := Oom.fuse_both _ _ _ _ _ _ q864 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q866 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996) (Int.ofNat 1)
                                                             have q867 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999)
                                                             have q868 := Oom.fuse_right _ _ _ _ _ _ q866 (Oom.V c.dS) (Int.negSucc 999999999999999999)
                                                               (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999) q867
                                                             have q869 := Oom.fuse_cancel _ _ _ _ _ _ q868 q20 (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q870 := Oom.fuse_both _ _ _ _ _ _ q869 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q871 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000) (Int.ofNat 1)
                                                             have q872 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             have q873 := Oom.fuse_right _ _ _ _ _ _ q871 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q872
                                                             have q874 := Oom.fuse_cancel _ _ _ _ _ _ q873 (Oom.V c.dS) (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999) (Int.ofNat 1)
                                                               (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q875 := Oom.fuse_both _ _ _ _ _ _ q874 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q876 := Oom.fuse_nil (Int.ofNat 1)
                                                               (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q877 := Oom.fuse_cancel _ _ _ _ _ _ q876 (Oom.V c.M)
                                                               (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                               (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q878 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             have q879 := Oom.fuse_both _ _ _ _ _ _ q877 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q878
                                                             have q880 := Oom.fuse_pos _ _ _ _ _ _ q879 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q881 := Oom.fuse_pos _ _ _ _ _ _ q875 rfl rfl rfl true _ q880 q134
                                                             have q882 := Oom.fuse_pos _ _ _ _ _ _ q870 rfl rfl rfl true _ q881 q149
                                                             have q883 := Oom.fuse_pos _ _ _ _ _ _ q865 rfl rfl rfl true _ q882 q164
                                                             have q884 := Oom.fuse_both _ _ _ _ _ _ q303 q22 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000009999) rfl
                                                             have q885 := Oom.fuse_cancel _ _ _ _ _ _ q884 q24 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q886 := Oom.fuse_both _ _ _ _ _ _ q885 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q887 := Oom.fuse_pos _ _ _ _ _ _ q886 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q883 q343
                                                             have q888 := Oom.fuse_both _ _ _ _ _ _ q772 q24 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                                                             have q889 := Oom.fuse_cancel _ _ _ _ _ _ q888 q26 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q890 := Oom.fuse_both _ _ _ _ _ _ q889 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q891 := Oom.fuse_pos _ _ _ _ _ _ q890 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q887 q358
                                                             have q892 := Oom.fuse_pos _ _ _ _ _ _ q860 rfl rfl rfl true _ q891 q373
                                                             have q893 := Oom.fuse_cancel _ _ _ _ _ _ q487 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q894 := Oom.fuse_both _ _ _ _ _ _ q893 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q895 := Oom.fuse_neg _ _ _ _ _ _ q894 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q892
                                                             have q896 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q483 q856 q895)
                                                             have q897 := Oom.fuse_pos _ _ _ _ _ _ q475 rfl rfl rfl true _ Oom.miss_zero q896
                                                             have q898 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q451) _ (@Eq.refl ℕ 8) (@Eq.refl Bool true)
                                                             have q899 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 8)
                                                             have q900 := Oom.fuse_right _ _ _ _ _ _ q899 q22 (Int.ofNat 8) (Int.negSucc 0) rfl
                                                             have q901 := Oom.fuse_left _ _ _ _ _ _ q900 q597 (Int.ofNat 8) (Int.ofNat 1) rfl
                                                             have q902 := Oom.fuse_cancel _ _ _ _ _ _ q901 q454 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q903 := Oom.fuse_both _ _ _ _ _ _ q902 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q904 := Oom.fuse_neg _ _ _ _ _ _ q903 rfl rfl rfl false false q616
                                                             have q905 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 8) (Int.ofNat 1)
                                                             have q906 := Oom.fuse_right _ _ _ _ _ _ q905 q20 (Int.negSucc 999999999999999999) (Int.negSucc 7999999999999999999) rfl
                                                             have q907 := Oom.fuse_cancel _ _ _ _ _ _ q906 q22 (Int.negSucc 7) (Int.ofNat 1) rfl
                                                             have q908 := Oom.fuse_both _ _ _ _ _ _ q907 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q909 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 8000000000000000000) (Int.ofNat 1)
                                                             have q910 := Oom.fuse_right _ _ _ _ _ _ q909 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 7999999999999999999999999999999999999) rfl
                                                             have q911 := Oom.fuse_cancel _ _ _ _ _ _ q910 q20 (Int.negSucc 7999999999999999999) (Int.ofNat 1) rfl
                                                             have q912 := Oom.fuse_both _ _ _ _ _ _ q911 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q913 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 8000000000000000000000000000000000000) (Int.ofNat 1)
                                                             have q914 := Oom.fuse_right _ _ _ _ _ _ q913 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 7999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                             have q915 := Oom.fuse_cancel _ _ _ _ _ _ q914 (Oom.V c.dS) (Int.negSucc 7999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q916 := Oom.fuse_both _ _ _ _ _ _ q915 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q917 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q918 := Oom.fuse_cancel _ _ _ _ _ _ q917 (Oom.V c.M) (Int.negSucc 7999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                               (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q919 := @Eq.refl ℤ (Int.negSucc 8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             have q920 := Oom.fuse_both _ _ _ _ _ _ q918 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q919
                                                             have q921 := Oom.fuse_pos _ _ _ _ _ _ q920 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q922 := Oom.fuse_pos _ _ _ _ _ _ q916 rfl rfl rfl true _ q921 q134
                                                             have q923 := Oom.fuse_pos _ _ _ _ _ _ q912 rfl rfl rfl true _ q922 q149
                                                             have q924 := Oom.fuse_pos _ _ _ _ _ _ q908 rfl rfl rfl true _ q923 q164
                                                             have q925 := Oom.fuse_right _ _ _ _ _ _ q19 q22 (Int.ofNat 8) (Int.negSucc 7) rfl
                                                             have q926 := Oom.fuse_cancel _ _ _ _ _ _ q925 q454 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q927 := Oom.fuse_both _ _ _ _ _ _ q926 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q928 := Oom.fuse_neg _ _ _ _ _ _ q927 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q924
                                                             have q929 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q454 (Oom.dot (Int.ofNat 8) q597 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                               (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q454 Oom.dotZ))) _ q898 q904 q928
                                                             have q930 := Oom.fuse_pos _ _ _ _ _ _ q469 rfl rfl rfl true _ q897 (Oom.FM.Forward.toHolds _ _ q929)
                                                             have q931 := Oom.fuse_neg _ _ _ _ _ _ q462 rfl rfl rfl false false q930
                                                             have q932 := Oom.FM.Forward.lift2 _ _ _ q458 q931 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q271 q453 _ _ (@Eq.refl ℤ
                                                               (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q377)
                                                             have q933 := Oom.fuse_cancel _ _ _ _ _ _ q260 q453 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q934 := Oom.fuse_both _ _ _ _ _ _ q933 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q935 := Oom.fuse_pos _ _ _ _ _ _ q934 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q932)
                                                             have q936 := Oom.fuse_left _ _ _ _ _ _ q271 q453 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q937 := Oom.fuse_cancel _ _ _ _ _ _ q936 (Oom.L (Nat.card I)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q938 := Oom.fuse_both _ _ _ _ _ _ q937 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q939 := Oom.fuse_neg _ _ _ _ _ _ q938 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q935
                                                             have q940 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card I)) (Oom.dot (Int.ofNat 1) q453 Oom.dotZ)))) _
                                                               (@Oom.Laws.L_leRow _ _ bases) q939
                                                             have q941 := Oom.fuse_cancel _ _ _ _ _ _ q260 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q942 := Oom.fuse_both _ _ _ _ _ _ q941 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q943 := Oom.fuse_pos _ _ _ _ _ _ q942 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q940)
                                                             have q944 := Oom.fuse_left _ _ _ _ _ _ q271 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q945 := Oom.fuse_cancel _ _ _ _ _ _ q944 q444 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q946 := Oom.fuse_both _ _ _ _ _ _ q945 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q947 := Oom.fuse_neg _ _ _ _ _ _ q946 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q943
                                                             have q948 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q444 (Oom.dot (Int.ofNat 1) q390 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                               (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q444 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card I)) Oom.dotZ)))) _ q383 q448 q947
                                                             have q949 := Oom.fuse_cancel _ _ _ _ _ _ q260 q444 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q950 := Oom.fuse_both _ _ _ _ _ _ q949 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q951 := Oom.fuse_pos _ _ _ _ _ _ q950 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q948)
                                                             have q952 := Oom.fuse_left _ _ _ _ _ _ q271 q444 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q953 := Oom.fuse_cancel _ _ _ _ _ _ q952 q264 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q954 := Oom.fuse_both _ _ _ _ _ _ q953 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q955 := Oom.fuse_neg _ _ _ _ _ _ q954 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q951
                                                             have q956 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q264 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false
                                                               (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q264 (Oom.dot (Int.ofNat 1) q444 Oom.dotZ)))) _ q289 q382 q955
                                                             have q957 := Oom.fuse_left _ _ _ _ _ _ q260 (Oom.L (2 ^ shield 64)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q958 := Oom.fuse_cancel _ _ _ _ _ _ q957 q264 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q959 := Oom.fuse_both _ _ _ _ _ _ q958 Oom.dotU (Int.negSucc 65) (Int.ofNat 2) (Int.negSucc 63) (@Eq.refl ℤ (Int.negSucc 63))
                                                             have q960 := Oom.fuse_pos _ _ _ _ _ _ q959 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q288 (Oom.FM.Forward.toHolds _ _ q956)
                                                             have q961 := Oom.fuse_neg _ _ _ _ _ _ q275 rfl rfl rfl false false q960
                                                             have q962 := Oom.fuse_nil (Int.ofNat 1)
                                                               (Int.ofNat 1000000000000000000999999999999999990000000000000010007999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 1000000000000000000999999999999999990000000000000010007999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067)
                                                             have q963 := Oom.fuse_cancel _ _ _ _ _ _ q962 (Oom.V c.M)
                                                               (Int.negSucc 1000000000000000000999999999999999990000000000000010007999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                               (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q964 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010007999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066)
                                                             have q965 := Oom.fuse_both _ _ _ _ _ _ q963 Oom.dotU (Int.negSucc 66) (Int.negSucc 999999999999999999) (Int.negSucc 0) q964
                                                             have q966 := Oom.fuse_pos _ _ _ _ _ _ q965 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q967 := Oom.fuse_both _ _ _ _ _ _ q320 Oom.dotU (Int.negSucc 66) (Int.ofNat 0) (Int.negSucc 66) rfl
                                                             have q968 := Oom.fuse_pos _ _ _ _ _ _ q967 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q966 q134
                                                             have q969 := Oom.fuse_both _ _ _ _ _ _ q315 Oom.dotU (Int.negSucc 66) (Int.ofNat 0) (Int.negSucc 66) rfl
                                                             have q970 := Oom.fuse_pos _ _ _ _ _ _ q969 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q968 q149
                                                             have q971 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.negSucc 66) (Int.ofNat 0) (Int.negSucc 66) rfl
                                                             have q972 := Oom.fuse_pos _ _ _ _ _ _ q971 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q970 q164
                                                             have q973 := Oom.fuse_both _ _ _ _ _ _ q305 Oom.dotU (Int.negSucc 66) (Int.ofNat 0) (Int.negSucc 66) rfl
                                                             have q974 := Oom.fuse_pos _ _ _ _ _ _ q973 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q972 q343
                                                             have q975 := Oom.fuse_both _ _ _ _ _ _ q300 Oom.dotU (Int.negSucc 66) (Int.ofNat 0) (Int.negSucc 66) rfl
                                                             have q976 := Oom.fuse_pos _ _ _ _ _ _ q975 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q974 q358
                                                             have q977 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.negSucc 66) (Int.ofNat 0) (Int.negSucc 66) rfl
                                                             have q978 := Oom.fuse_pos _ _ _ _ _ _ q977 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q976 q373
                                                             have q979 := Oom.fuse_cancel _ _ _ _ _ _ q271 q238 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q980 := Oom.fuse_both _ _ _ _ _ _ q979 Oom.dotU (Int.negSucc 0) (Int.ofNat 66) (Int.negSucc 66) (@Eq.refl ℤ (Int.negSucc 66))
                                                             have q981 := Oom.fuse_neg _ _ _ _ _ _ q980 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q978
                                                             have q982 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q267 q961 q981)
                                                             have q983 := Oom.fuse_pos _ _ _ _ _ _ q262 rfl rfl rfl true _ Oom.miss_zero q982
                                                             have q984 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q209) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                                                             have q985 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                             have q986 := Oom.fuse_right _ _ _ _ _ _ q985 q22 (Int.ofNat 20000) (Int.negSucc 9999) rfl
                                                             let q987 := Oom.L q208
                                                             have q988 := Oom.fuse_left _ _ _ _ _ _ q986 q987 (Int.ofNat 2) (Int.ofNat 1) rfl
                                                             have q989 := Oom.fuse_cancel _ _ _ _ _ _ q988 q237 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q990 := Oom.fuse_both _ _ _ _ _ _ q989 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 4) rfl
                                                             have q991 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q208))
                                                             have q992 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
                                                             have q993 := Oom.fuse_left _ _ _ _ _ _ q992 q22 (Int.negSucc 9999) (Int.negSucc 2499) rfl
                                                             have q994 := Oom.fuse_cancel _ _ _ _ _ _ q993 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q995 := Oom.fuse_both _ _ _ _ _ _ q994 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q996 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500) (Int.ofNat 1)
                                                             have q997 := Oom.fuse_right _ _ _ _ _ _ q996 q20 (Int.negSucc 999999999999999999) (Int.negSucc 2499999999999999999999) rfl
                                                             have q998 := Oom.fuse_cancel _ _ _ _ _ _ q997 q22 (Int.negSucc 2499) (Int.ofNat 1) rfl
                                                             have q999 := Oom.fuse_both _ _ _ _ _ _ q998 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1000 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500000000000000000000) (Int.ofNat 1)
                                                             have q1001 := Oom.fuse_right _ _ _ _ _ _ q1000 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 2499999999999999999999999999999999999999) rfl
                                                             have q1002 := Oom.fuse_cancel _ _ _ _ _ _ q1001 q20 (Int.negSucc 2499999999999999999999) (Int.ofNat 1) rfl
                                                             have q1003 := Oom.fuse_both _ _ _ _ _ _ q1002 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1004 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500000000000000000000000000000000000000) (Int.ofNat 1)
                                                             have q1005 := Oom.fuse_right _ _ _ _ _ _ q1004 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 2499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                             have q1006 := Oom.fuse_cancel _ _ _ _ _ _ q1005 (Oom.V c.dS) (Int.negSucc 2499999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1007 := Oom.fuse_both _ _ _ _ _ _ q1006 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1008 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q1009 := Oom.fuse_cancel _ _ _ _ _ _ q1008 (Oom.V c.M) (Int.negSucc 2499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                               (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1010 := @Eq.refl ℤ (Int.negSucc 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             have q1011 := Oom.fuse_both _ _ _ _ _ _ q1009 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1010
                                                             have q1012 := Oom.fuse_pos _ _ _ _ _ _ q1011 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q1013 := Oom.fuse_pos _ _ _ _ _ _ q1007 rfl rfl rfl true _ q1012 q134
                                                             have q1014 := Oom.fuse_pos _ _ _ _ _ _ q1003 rfl rfl rfl true _ q1013 q149
                                                             have q1015 := Oom.fuse_pos _ _ _ _ _ _ q999 rfl rfl rfl true _ q1014 q164
                                                             have q1016 := Oom.fuse_pos _ _ _ _ _ _ q995 rfl rfl rfl true _ q1015 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                                                             have q1017 := Oom.fuse_left _ _ _ _ _ _ q578 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1018 := Oom.fuse_cancel _ _ _ _ _ _ q1017 q987 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1019 := Oom.fuse_both _ _ _ _ _ _ q1018 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                             have q1020 := Oom.fuse_neg _ _ _ _ _ _ q1019 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1016
                                                             let q1021 := Nat.clog 2 q3
                                                             let q1022 := max q1021 (Nat.clog 2 (Nat.card I))
                                                             have q1023 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1022 + 1)))
                                                             have q1024 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two (c.h / 2)))
                                                             have q1025 := And.left (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.h / 2)))
                                                             let q1026 := Oom.L (c.h / 2)
                                                             have q1027 := Oom.fuse_left _ _ _ _ _ _ q578 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1028 := Oom.fuse_left _ _ _ _ _ _ q1027 q573 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1029 := Oom.fuse_cancel _ _ _ _ _ _ q1028 q1026 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1030 := Oom.fuse_both _ _ _ _ _ _ q1029 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q1031 := Oom.fuse_left _ _ _ _ _ _ q568 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1032 := Oom.fuse_cancel _ _ _ _ _ _ q1031 q573 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1033 := Oom.fuse_both _ _ _ _ _ _ q1032 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q1034 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.L 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q1035 := Oom.fuse_both _ _ _ _ _ _ q1034 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                             have q1036 := Oom.fuse_pos _ _ _ _ _ _ q1035 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)))
                                                             have q1037 := Oom.fuse_pos _ _ _ _ _ _ q1033 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1036 (Oom.FM.Forward.toHolds _ _ q650)
                                                             have q1038 := Oom.fuse_neg _ _ _ _ _ _ q1030 rfl rfl rfl false false q1037
                                                             have q1039 := Oom.fuse_right _ _ _ _ _ _ q415 q20 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                             have q1040 := Oom.fuse_cancel _ _ _ _ _ _ q1039 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q1041 := Oom.fuse_both _ _ _ _ _ _ q1040 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1042 := Oom.fuse_pos _ _ _ _ _ _ q1041 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q425 q164
                                                             have q1043 := Oom.fuse_cancel _ _ _ _ _ _ q596 q1026 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1044 := Oom.fuse_both _ _ _ _ _ _ q1043 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                             have q1045 := Oom.fuse_neg _ _ _ _ _ _ q1044 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1042
                                                             have q1046 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1026 (Oom.dot (Int.ofNat 1) q573 (Oom.dot (Int.negSucc 0)
                                                               (Oom.L 2) Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1026 Oom.dotZ))) _ q1025 q1038 q1045
                                                             have q1047 := Oom.fuse_cancel _ _ _ _ _ _ q568 q1026 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1048 := Oom.fuse_both _ _ _ _ _ _ q1047 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                             have q1049 := Oom.fuse_pos _ _ _ _ _ _ q1048 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1046)
                                                             have q1050 := Oom.fuse_left _ _ _ _ _ _ q578 q1026 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             let q1051 := Oom.L q1021
                                                             have q1052 := Oom.fuse_cancel _ _ _ _ _ _ q1050 q1051 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1053 := Oom.fuse_both _ _ _ _ _ _ q1052 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q1054 := Oom.fuse_neg _ _ _ _ _ _ q1053 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1049
                                                             have q1055 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1051 (Oom.dot (Int.ofNat 1) q1026 Oom.dotZ)))) _ q1024 q1054
                                                             have q1056 := Oom.fuse_cancel _ _ _ _ _ _ q992 q22 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                             have q1057 := Oom.fuse_cancel _ _ _ _ _ _ q1056 q1051 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1058 := Oom.fuse_both _ _ _ _ _ _ q1057 Oom.dotU (Int.negSucc 2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1059 := Oom.fuse_pos _ _ _ _ _ _ q1058 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl)
                                                               (Oom.FM.Forward.toHolds _ _ q1055)
                                                             have q1060 := Oom.fuse_left _ _ _ _ _ _ q578 q1051 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             let q1061 := Oom.L q1022
                                                             have q1062 := Oom.fuse_cancel _ _ _ _ _ _ q1060 q1061 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1063 := Oom.fuse_both _ _ _ _ _ _ q1062 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                             have q1064 := Oom.fuse_neg _ _ _ _ _ _ q1063 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1059
                                                             let q1065 := Nat.clog 2 q450
                                                             have q1066 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1065 + Nat.clog 2 q451))
                                                             have q1067 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.E_eq c)))
                                                             have q1068 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 c.T + Nat.clog 2 c.P))
                                                             have q1069 := Oom.fuse_right _ _ _ _ _ _ q60 (Oom.V c.dS) (Int.ofNat 4) (Int.ofNat 4) rfl
                                                             have q1070 := Oom.fuse_left _ _ _ _ _ _ q1069 q22 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                             have q1071 := Oom.fuse_cancel _ _ _ _ _ _ q1070 (Oom.L (Nat.clog 2 c.T)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1072 := Oom.fuse_both _ _ _ _ _ _ q1071 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1073 := Oom.fuse_left _ _ _ _ _ _ q618 (Oom.V c.dS) (Int.ofNat 4) (Int.ofNat 4) rfl
                                                             have q1074 := Oom.fuse_right _ _ _ _ _ _ q1073 q20 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                                                             have q1075 := Oom.fuse_cancel _ _ _ _ _ _ q1074 q22 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                                             have q1076 := Oom.fuse_both _ _ _ _ _ _ q1075 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1077 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999996) (Int.ofNat 1)
                                                             have q1078 := Oom.fuse_right _ _ _ _ _ _ q1077 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 9999999999999999999999999999999999999995999999999999999999999999999999999999999999999999999999) rfl
                                                             have q1079 := Oom.fuse_cancel _ _ _ _ _ _ q1078 (Oom.V c.dS) (Int.negSucc 9999999999999999999999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1080 := Oom.fuse_both _ _ _ _ _ _ q1079 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1081 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 9999999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q1082 := Oom.fuse_cancel _ _ _ _ _ _ q1081 (Oom.V c.M) (Int.negSucc 9999999999999999999999999999999999999995999999999999999999999999999999999999999999999999999999)
                                                               (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1083 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             have q1084 := Oom.fuse_both _ _ _ _ _ _ q1082 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1083
                                                             have q1085 := Oom.fuse_pos _ _ _ _ _ _ q1084 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q1086 := Oom.fuse_pos _ _ _ _ _ _ q1080 rfl rfl rfl true _ q1085 q134
                                                             have q1087 := Oom.fuse_both _ _ _ _ _ _ q622 (Oom.V c.dS) (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999995) rfl
                                                             have q1088 := Oom.fuse_cancel _ _ _ _ _ _ q1087 q20 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
                                                             have q1089 := Oom.fuse_both _ _ _ _ _ _ q1088 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1090 := Oom.fuse_pos _ _ _ _ _ _ q1089 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1086 q149
                                                             have q1091 := Oom.fuse_pos _ _ _ _ _ _ q1076 rfl rfl rfl true _ q1090 q164
                                                             have q1092 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.T_eq c)))
                                                             have q1093 := Oom.fuse_right _ _ _ _ _ _ q19 (Oom.V c.dS) (Int.ofNat 4) (Int.negSucc 3) rfl
                                                             have q1094 := Oom.fuse_left _ _ _ _ _ _ q1093 (Oom.L (Nat.clog 2 q530)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1095 := Oom.fuse_cancel _ _ _ _ _ _ q1094 (Oom.L (Nat.clog 2 c.T)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1096 := Oom.fuse_both _ _ _ _ _ _ q1095 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1097 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dT))
                                                             have q1098 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dT_eq c))
                                                             have q1099 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.S ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                             have q1100 := Oom.fuse_right _ _ _ _ _ _ q698 (Oom.V c.dS) (Int.ofNat 4) (Int.negSucc 0) rfl
                                                             have q1101 := Oom.fuse_left _ _ _ _ _ _ q1100 (Oom.L c.S) (Int.ofNat 4) (Int.ofNat 1) rfl
                                                             let q1102 := Oom.L (c.S ^ 4)
                                                             have q1103 := Oom.fuse_cancel _ _ _ _ _ _ q1101 q1102 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1104 := Oom.fuse_both _ _ _ _ _ _ q1103 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1105 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.S_eq c))
                                                             have q1106 := Oom.fuse_right _ _ _ _ _ _ q19 (Oom.V c.dS) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1107 := Oom.fuse_left _ _ _ _ _ _ q1106 (Oom.L (2 ^ c.dS)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1108 := Oom.fuse_cancel _ _ _ _ _ _ q1107 (Oom.L c.S) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1109 := Oom.fuse_both _ _ _ _ _ _ q1108 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1110 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q1111 := Oom.fuse_cancel _ _ _ _ _ _ q1110 (Oom.L (2 ^ c.dS)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1112 := Oom.fuse_both _ _ _ _ _ _ q1111 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q1113 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dS)) (Oom.dot (Int.ofNat 1) (Oom.V c.dS) Oom.dotZ)))
                                                               (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS)))
                                                             have q1114 := Oom.fuse_pos _ _ _ _ _ _ q1112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1113
                                                             have q1115 := Oom.fuse_neg _ _ _ _ _ _ q1109 rfl rfl rfl false false q1114
                                                             have q1116 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.S) (Oom.dot (Int.ofNat 1) (Oom.L
                                                               (2 ^ c.dS)) Oom.dotZ)))) _ q1105 q1115
                                                             have q1117 := Oom.fuse_cancel _ _ _ _ _ _ q1110 (Oom.L c.S) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1118 := Oom.fuse_both _ _ _ _ _ _ q1117 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q1119 := Oom.fuse_pos _ _ _ _ _ _ q1118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1116)
                                                             have q1120 := Oom.fuse_neg _ _ _ _ _ _ q1104 rfl rfl rfl false false q1119
                                                             have q1121 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
                                                             have q1122 := Oom.fuse_right _ _ _ _ _ _ q1121 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 3999999999999999999999999999999999999999999999999999999) rfl
                                                             have q1123 := Oom.fuse_cancel _ _ _ _ _ _ q1122 (Oom.V c.dS) (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1124 := Oom.fuse_both _ _ _ _ _ _ q1123 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1125 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q1126 := Oom.fuse_cancel _ _ _ _ _ _ q1125 (Oom.V c.M) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1127 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             have q1128 := Oom.fuse_both _ _ _ _ _ _ q1126 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1127
                                                             have q1129 := Oom.fuse_pos _ _ _ _ _ _ q1128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q1130 := Oom.fuse_pos _ _ _ _ _ _ q1124 rfl rfl rfl true _ q1129 q134
                                                             have q1131 := Oom.fuse_cancel _ _ _ _ _ _ q1093 q1102 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1132 := Oom.fuse_both _ _ _ _ _ _ q1131 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q1133 := Oom.fuse_neg _ _ _ _ _ _ q1132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1130
                                                             have q1134 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1102 (Oom.dot (Int.ofNat 4) (Oom.L c.S) Oom.dotZ)))) (Oom.Miss false
                                                               (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1102 Oom.dotZ))) _ q1099 q1120 q1133
                                                             have q1135 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.V c.dS) (Int.negSucc 3) (Int.ofNat 4) rfl
                                                             have q1136 := Oom.fuse_cancel _ _ _ _ _ _ q1135 q1102 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1137 := Oom.fuse_both _ _ _ _ _ _ q1136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q1138 := Oom.fuse_pos _ _ _ _ _ _ q1137 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1134)
                                                             have q1139 := Oom.fuse_left _ _ _ _ _ _ q1093 q1102 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1140 := Oom.fuse_cancel _ _ _ _ _ _ q1139 (Oom.L c.dT) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1141 := Oom.fuse_both _ _ _ _ _ _ q1140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1142 := Oom.fuse_neg _ _ _ _ _ _ q1141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1138
                                                             have q1143 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dT) (Oom.dot (Int.ofNat 1) q1102 Oom.dotZ)))) _ q1098 q1142
                                                             have q1144 := Oom.fuse_cancel _ _ _ _ _ _ q1135 (Oom.L c.dT) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1145 := Oom.fuse_both _ _ _ _ _ _ q1144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q1146 := Oom.fuse_pos _ _ _ _ _ _ q1145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1143)
                                                             have q1147 := Oom.fuse_left _ _ _ _ _ _ q1093 (Oom.L c.dT) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1148 := Oom.fuse_cancel _ _ _ _ _ _ q1147 (Oom.L (Nat.clog 2 q530)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1149 := Oom.fuse_both _ _ _ _ _ _ q1148 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1150 := Oom.fuse_neg _ _ _ _ _ _ q1149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1146
                                                             have q1151 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q530)) (Oom.dot (Int.ofNat 1)
                                                               (Oom.L c.dT) Oom.dotZ)))) _ q1097 q1150
                                                             have q1152 := Oom.fuse_cancel _ _ _ _ _ _ q1135 (Oom.L (Nat.clog 2 q530)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1153 := Oom.fuse_both _ _ _ _ _ _ q1152 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1154 := Oom.fuse_pos _ _ _ _ _ _ q1153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1151)
                                                             have q1155 := Oom.fuse_neg _ _ _ _ _ _ q1096 rfl rfl rfl false false q1154
                                                             have q1156 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.T)) (Oom.dot (Int.ofNat 1) (Oom.L
                                                               (Nat.clog 2 q530)) Oom.dotZ)))) _ q1092 q1155
                                                             have q1157 := Oom.fuse_pos _ _ _ _ _ _ q1072 rfl rfl rfl true _ q1091 (Oom.FM.Forward.toHolds _ _ q1156)
                                                             have q1158 := Oom.fuse_left _ _ _ _ _ _ q578 (Oom.L (Nat.clog 2 c.T)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             let q1159 := Oom.L (Nat.clog 2 c.T + Nat.clog 2 c.P)
                                                             have q1160 := Oom.fuse_cancel _ _ _ _ _ _ q1158 q1159 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1161 := Oom.fuse_both _ _ _ _ _ _ q1160 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1162 := Oom.fuse_neg _ _ _ _ _ _ q1161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1157
                                                             have q1163 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.P_eq c)))
                                                             let q1164 := Nat.clog 2 q544
                                                             have q1165 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1164 + Nat.clog 2 c.h))
                                                             have q1166 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.h))
                                                             have q1167 := Oom.fuse_left _ _ _ _ _ _ q578 q573 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1168 := Oom.fuse_cancel _ _ _ _ _ _ q1167 (Oom.L q1164) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1169 := Oom.fuse_both _ _ _ _ _ _ q1168 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1170 := Oom.fuse_cancel _ _ _ _ _ _ q568 q573 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1171 := Oom.fuse_both _ _ _ _ _ _ q1170 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q1172 := Oom.fuse_pos _ _ _ _ _ _ q1171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q650)
                                                             have q1173 := Oom.fuse_neg _ _ _ _ _ _ q1169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1172
                                                             have q1174 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1164) (Oom.dot (Int.ofNat 1) q573 Oom.dotZ)))) _ q1166 q1173
                                                             have q1175 := Oom.fuse_cancel _ _ _ _ _ _ q568 (Oom.L q1164) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1176 := Oom.fuse_both _ _ _ _ _ _ q1175 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1177 := Oom.fuse_pos _ _ _ _ _ _ q1176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1174)
                                                             let q1178 := Oom.L (q1164 + Nat.clog 2 c.h)
                                                             have q1179 := Oom.fuse_left _ _ _ _ _ _ q578 (Oom.L q1164) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1180 := Oom.fuse_cancel _ _ _ _ _ _ q1179 q1178 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1181 := Oom.fuse_both _ _ _ _ _ _ q1180 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1182 := Oom.fuse_neg _ _ _ _ _ _ q1181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1177
                                                             let q1183 := Oom.L (Nat.clog 2 c.h)
                                                             have q1184 := Oom.fuse_right _ _ _ _ _ _ q60 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1185 := Oom.fuse_left _ _ _ _ _ _ q1184 q22 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                             have q1186 := Oom.fuse_right _ _ _ _ _ _ q1185 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1187 := Oom.fuse_cancel _ _ _ _ _ _ q1186 q1183 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1188 := Oom.fuse_both _ _ _ _ _ _ q1187 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.ofNat 14) rfl
                                                             have q1189 := Oom.fuse_right _ _ _ _ _ _ q60 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1190 := Oom.fuse_left _ _ _ _ _ _ q1189 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1191 := Oom.fuse_left _ _ _ _ _ _ q1190 q22 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                             have q1192 := Oom.fuse_cancel _ _ _ _ _ _ q1191 (Oom.L c.M) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1193 := Oom.fuse_both _ _ _ _ _ _ q1192 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                                                             have q1194 := Oom.fuse_left _ _ _ _ _ _ q618 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1195 := Oom.fuse_left _ _ _ _ _ _ q1194 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1196 := Oom.fuse_right _ _ _ _ _ _ q1195 q20 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                                                             have q1197 := Oom.fuse_cancel _ _ _ _ _ _ q1196 q22 (Int.negSucc 9999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1198 := Oom.fuse_both _ _ _ _ _ _ q1197 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) rfl
                                                             have q1199 := Oom.fuse_left _ _ _ _ _ _ q622 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1200 := Oom.fuse_both _ _ _ _ _ _ q1199 (Oom.V c.dS) (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999998) rfl
                                                             have q1201 := Oom.fuse_cancel _ _ _ _ _ _ q1200 q20 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) rfl
                                                             have q1202 := Oom.fuse_both _ _ _ _ _ _ q1201 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
                                                             have q1203 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999999) (Int.ofNat 1)
                                                             have q1204 := Oom.fuse_both _ _ _ _ _ _ q1203 (Oom.V c.M) (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998) rfl
                                                             have q1205 := Oom.fuse_cancel _ _ _ _ _ _ q1204 (Oom.V c.dS) (Int.negSucc 9999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1206 := Oom.fuse_both _ _ _ _ _ _ q1205 Oom.dotU (Int.ofNat 14) (Int.ofNat 0) (Int.ofNat 14) (@Eq.refl ℤ (Int.ofNat 14))
                                                             have q1207 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999)
                                                               (Int.ofNat 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998999999999999999986)
                                                             have q1208 := Oom.fuse_cancel _ _ _ _ _ _ q1207 (Oom.V c.M) (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998)
                                                               (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1209 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998999999999999999985)
                                                             have q1210 := Oom.fuse_both _ _ _ _ _ _ q1208 Oom.dotU (Int.ofNat 14) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1209
                                                             have q1211 := Oom.fuse_pos _ _ _ _ _ _ q1210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q1212 := Oom.fuse_pos _ _ _ _ _ _ q1206 rfl rfl rfl true _ q1211 q134
                                                             have q1213 := Oom.fuse_pos _ _ _ _ _ _ q1202 rfl rfl rfl true _ q1212 q149
                                                             have q1214 := Oom.fuse_pos _ _ _ _ _ _ q1198 rfl rfl rfl true _ q1213 q164
                                                             have q1215 := Oom.fuse_right _ _ _ _ _ _ q19 (Oom.V c.M) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1216 := Oom.fuse_left _ _ _ _ _ _ q1215 (Oom.L (2 ^ c.M)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1217 := Oom.fuse_cancel _ _ _ _ _ _ q1216 (Oom.L c.M) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1218 := Oom.fuse_both _ _ _ _ _ _ q1217 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1219 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q1220 := Oom.fuse_cancel _ _ _ _ _ _ q1219 (Oom.L (2 ^ c.M)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1221 := Oom.fuse_both _ _ _ _ _ _ q1220 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q1222 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.M)) (Oom.dot (Int.ofNat 1) (Oom.V c.M) Oom.dotZ)))
                                                               (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M)))
                                                             have q1223 := Oom.fuse_pos _ _ _ _ _ _ q1221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1222
                                                             have q1224 := Oom.fuse_neg _ _ _ _ _ _ q1218 rfl rfl rfl false false q1223
                                                             have q1225 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.M) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.M)) Oom.dotZ)))) _
                                                               (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q1224
                                                             have q1226 := Oom.fuse_pos _ _ _ _ _ _ q1193 rfl rfl rfl true _ q1214 (Oom.FM.Forward.toHolds _ _ q1225)
                                                             have q1227 := Oom.fuse_right _ _ _ _ _ _ q1106 (Oom.L c.M) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             let q1228 := Oom.L (Nat.clog 2 (c.p ^ shield 10000))
                                                             have q1229 := Oom.fuse_left _ _ _ _ _ _ q1227 q1228 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1230 := Oom.fuse_cancel _ _ _ _ _ _ q1229 q1183 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1231 := Oom.fuse_both _ _ _ _ _ _ q1230 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
                                                             let q1233 := Oom.L (Nat.clog 2 c.p * shield 10000)
                                                             let q1234 := Oom.L (Nat.clog 2 c.p)
                                                             let q1235 := Oom.dot (Int.ofNat 1) q1234 Oom.dotZ
                                                             have q1238 := fun (q1232 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1233 (Oom.dot (Int.ofNat 1) (Oom.L (shield 10000)) q1235))))
                                                               (q1236 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1233 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                               (@Oom.Order.ins _ q1233 _ _ _ (@Oom.Order.step _ _ q1234 _ _ q1235 rfl) rfl) q1232) q1236
                                                             have q1239 := Oom.fuse_left _ _ _ _ _ _ q1227 q1234 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1240 := Oom.fuse_left _ _ _ _ _ _ q1239 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q1241 := Oom.fuse_cancel _ _ _ _ _ _ q1240 q1233 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1242 := Oom.fuse_both _ _ _ _ _ _ q1241 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
                                                             have q1243 := Oom.fuse_left _ _ _ _ _ _ q60 (Oom.V c.dS) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1244 := Oom.fuse_left _ _ _ _ _ _ q1243 (Oom.L c.M) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1245 := Oom.fuse_left _ _ _ _ _ _ q1244 q1234 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1246 := Oom.fuse_cancel _ _ _ _ _ _ q1245 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1247 := Oom.fuse_both _ _ _ _ _ _ q1246 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) rfl
                                                             have q1248 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.p_eq c)))
                                                             have q1249 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dp))
                                                             have q1250 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dp_eq c))
                                                             let q1252 := Oom.L (c.M * c.S)
                                                             have q1254 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.M * c.S))
                                                             have q1256 := fun (q1251 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1252 (Oom.dot (Int.ofNat 1) (Oom.L c.S) (Oom.dot (Int.ofNat 1)
                                                               (Oom.L c.M) Oom.dotZ))))) (q1253 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1252 Oom.dotZ))) => And.left q1254 (@Oom.Order.restore _ _ _ _
                                                               (@Oom.Order.ins _ q1252 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1251) q1253
                                                             have q1257 := Oom.fuse_cancel _ _ _ _ _ _ q1106 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1258 := Oom.fuse_left _ _ _ _ _ _ q1257 (Oom.L c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1259 := Oom.fuse_cancel _ _ _ _ _ _ q1258 q1252 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1260 := Oom.fuse_both _ _ _ _ _ _ q1259 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1261 := Oom.fuse_neg _ _ _ _ _ _ q1260 rfl rfl rfl false false q1119
                                                             have q1262 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
                                                             have q1263 := Oom.fuse_right _ _ _ _ _ _ q1262 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 49999999999999999999999999999999999999999999999999999) rfl
                                                             have q1264 := Oom.fuse_cancel _ _ _ _ _ _ q1263 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1265 := Oom.fuse_both _ _ _ _ _ _ q1264 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 59))
                                                             have q1266 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000003)
                                                             have q1267 := Oom.fuse_cancel _ _ _ _ _ _ q1266 (Oom.V c.M) (Int.negSucc 49999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1268 := @Eq.refl ℤ (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000002)
                                                             have q1269 := Oom.fuse_both _ _ _ _ _ _ q1267 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1268
                                                             have q1270 := Oom.fuse_pos _ _ _ _ _ _ q1269 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q1271 := Oom.fuse_pos _ _ _ _ _ _ q1265 rfl rfl rfl true _ q1270 q134
                                                             have q1274 := fun (q1272 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.M) (Oom.dot (Int.negSucc 0) (Oom.L
                                                               (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q1272)
                                                             have q1275 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1276 := Oom.fuse_cancel _ _ _ _ _ _ q1275 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1277 := Oom.fuse_both _ _ _ _ _ _ q1276 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                                                             have q1278 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q1279 := Oom.fuse_both _ _ _ _ _ _ q1278 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
                                                             have q1280 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
                                                             have q1281 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q1280
                                                             have q1282 := Oom.fuse_pos _ _ _ _ _ _ q1279 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1281
                                                             have q1283 := Oom.fuse_neg _ _ _ _ _ _ q1277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1282
                                                             have q1284 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1274 q1283)
                                                             have q1285 := Oom.fuse_cancel _ _ _ _ _ _ q1243 (Oom.L c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q1286 := Oom.fuse_both _ _ _ _ _ _ q1285 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
                                                             have q1287 := Oom.fuse_pos _ _ _ _ _ _ q1286 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1271 q1284
                                                             have q1288 := Oom.fuse_cancel _ _ _ _ _ _ q1227 q1252 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1289 := Oom.fuse_both _ _ _ _ _ _ q1288 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1290 := Oom.fuse_neg _ _ _ _ _ _ q1289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1287
                                                             have q1291 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1256 q1261 q1290)
                                                             have q1292 := Oom.fuse_cancel _ _ _ _ _ _ q1110 (Oom.L c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q1293 := Oom.fuse_cancel _ _ _ _ _ _ q1292 q1252 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1294 := Oom.fuse_both _ _ _ _ _ _ q1293 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1295 := Oom.fuse_pos _ _ _ _ _ _ q1294 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1291
                                                             have q1296 := Oom.fuse_left _ _ _ _ _ _ q1227 q1252 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1297 := Oom.fuse_cancel _ _ _ _ _ _ q1296 (Oom.L c.dp) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1298 := Oom.fuse_both _ _ _ _ _ _ q1297 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1299 := Oom.fuse_neg _ _ _ _ _ _ q1298 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1295
                                                             have q1300 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dp) (Oom.dot (Int.ofNat 1) q1252 Oom.dotZ)))) _ q1250 q1299
                                                             have q1301 := Oom.fuse_cancel _ _ _ _ _ _ q1292 (Oom.L c.dp) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1302 := Oom.fuse_both _ _ _ _ _ _ q1301 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1303 := Oom.fuse_pos _ _ _ _ _ _ q1302 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1300)
                                                             let q1304 := Oom.L (Nat.clog 2 (2 ^ c.dp))
                                                             have q1305 := Oom.fuse_left _ _ _ _ _ _ q1227 (Oom.L c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1306 := Oom.fuse_cancel _ _ _ _ _ _ q1305 q1304 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1307 := Oom.fuse_both _ _ _ _ _ _ q1306 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1308 := Oom.fuse_neg _ _ _ _ _ _ q1307 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1303
                                                             have q1309 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1304 (Oom.dot (Int.ofNat 1) (Oom.L c.dp) Oom.dotZ)))) _ q1249 q1308
                                                             have q1310 := Oom.fuse_cancel _ _ _ _ _ _ q1292 q1304 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1311 := Oom.fuse_both _ _ _ _ _ _ q1310 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1312 := Oom.fuse_pos _ _ _ _ _ _ q1311 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1309)
                                                             have q1313 := Oom.fuse_left _ _ _ _ _ _ q1227 q1304 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1314 := Oom.fuse_cancel _ _ _ _ _ _ q1313 q1234 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1315 := Oom.fuse_both _ _ _ _ _ _ q1314 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1316 := Oom.fuse_neg _ _ _ _ _ _ q1315 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1312
                                                             have q1317 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1234 (Oom.dot (Int.ofNat 1) q1304 Oom.dotZ)))) _ q1248 q1316
                                                             have q1318 := Oom.fuse_cancel _ _ _ _ _ _ q1292 q1234 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1319 := Oom.fuse_both _ _ _ _ _ _ q1318 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1320 := Oom.fuse_pos _ _ _ _ _ _ q1319 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1317)
                                                             have q1321 := Oom.fuse_pos _ _ _ _ _ _ q1247 rfl rfl rfl true _ q1320 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 10000 (shield_eq 10000) 14 (@Eq.refl Bool true)))
                                                             have q1322 := Oom.fuse_neg _ _ _ _ _ _ q1242 rfl rfl rfl false false q1321
                                                             have q1323 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 500000000000000000000000000000000000000000000000000000000000000000000037)
                                                             have q1324 := Oom.fuse_cancel _ _ _ _ _ _ q1323 (Oom.V c.M) (Int.negSucc 499999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1325 := @Eq.refl ℤ (Int.negSucc 500000000000000000000000000000000000000000000000000000000000000000000036)
                                                             have q1326 := Oom.fuse_both _ _ _ _ _ _ q1324 Oom.dotU (Int.negSucc 36) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1325
                                                             have q1327 := Oom.fuse_pos _ _ _ _ _ _ q1326 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q1328 := Oom.fuse_right _ _ _ _ _ _ q35 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 499999999999999999999999999999999999999999999999999999) rfl
                                                             have q1329 := Oom.fuse_cancel _ _ _ _ _ _ q1328 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1330 := Oom.fuse_both _ _ _ _ _ _ q1329 Oom.dotU (Int.negSucc 73) (Int.ofNat 0) (Int.negSucc 36) (@Eq.refl ℤ (Int.negSucc 73))
                                                             have q1331 := Oom.fuse_pos _ _ _ _ _ _ q1330 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1327 q134
                                                             have q1332 := Oom.fuse_both _ _ _ _ _ _ q1285 Oom.dotU (Int.negSucc 14) (Int.negSucc 58) (Int.negSucc 73) rfl
                                                             have q1333 := Oom.fuse_pos _ _ _ _ _ _ q1332 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1331 q1284
                                                             have q1334 := Oom.fuse_cancel _ _ _ _ _ _ q1227 q1233 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1335 := Oom.fuse_both _ _ _ _ _ _ q1334 Oom.dotU (Int.negSucc 0) (Int.ofNat 14) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
                                                             have q1336 := Oom.fuse_neg _ _ _ _ _ _ q1335 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1333
                                                             have q1337 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1238 q1322 q1336)
                                                             have q1338 := Oom.fuse_cancel _ _ _ _ _ _ q1292 q1233 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1339 := Oom.fuse_both _ _ _ _ _ _ q1338 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1340 := Oom.fuse_pos _ _ _ _ _ _ q1339 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1337
                                                             have q1341 := Oom.fuse_left _ _ _ _ _ _ q1227 q1233 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1342 := Oom.fuse_cancel _ _ _ _ _ _ q1341 q1228 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1343 := Oom.fuse_both _ _ _ _ _ _ q1342 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
                                                             have q1344 := Oom.fuse_neg _ _ _ _ _ _ q1343 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1340
                                                             have q1345 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1228 (Oom.dot (Int.ofNat 1) q1233 Oom.dotZ)))) _
                                                               (@Oom.Laws.L_leRow _ _ (@Oom.C.pow _ _)) q1344
                                                             have q1346 := Oom.fuse_cancel _ _ _ _ _ _ q1292 q1228 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1347 := Oom.fuse_both _ _ _ _ _ _ q1346 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1348 := Oom.fuse_pos _ _ _ _ _ _ q1347 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1345)
                                                             have q1349 := Oom.fuse_neg _ _ _ _ _ _ q1231 rfl rfl rfl false false q1348
                                                             have q1350 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1183 (Oom.dot (Int.ofNat 1) q1228 Oom.dotZ)))) _
                                                               (@Oom.Laws.L_leRow _ _ (@Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.h_eq c)))) q1349
                                                             have q1351 := Oom.fuse_pos _ _ _ _ _ _ q1188 rfl rfl rfl true _ q1226 (Oom.FM.Forward.toHolds _ _ q1350)
                                                             have q1352 := Oom.fuse_left _ _ _ _ _ _ q578 q1183 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1353 := Oom.fuse_cancel _ _ _ _ _ _ q1352 q1178 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1354 := Oom.fuse_both _ _ _ _ _ _ q1353 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1355 := Oom.fuse_neg _ _ _ _ _ _ q1354 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1351
                                                             have q1356 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1178 (Oom.dot (Int.ofNat 1) (Oom.L q1164) Oom.dotZ)))) (Oom.Miss false
                                                               (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1178 (Oom.dot (Int.ofNat 1) q1183 Oom.dotZ)))) _ (And.left q1165) q1182 q1355
                                                             have q1357 := Oom.fuse_cancel _ _ _ _ _ _ q568 q1178 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1358 := Oom.fuse_both _ _ _ _ _ _ q1357 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                             have q1359 := Oom.fuse_pos _ _ _ _ _ _ q1358 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1356)
                                                             have q1360 := Oom.fuse_left _ _ _ _ _ _ q578 q1178 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             let q1361 := Oom.L (Nat.clog 2 q545)
                                                             have q1362 := Oom.fuse_cancel _ _ _ _ _ _ q1360 q1361 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1363 := Oom.fuse_both _ _ _ _ _ _ q1362 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1364 := Oom.fuse_neg _ _ _ _ _ _ q1363 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1359
                                                             have q1365 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1361 (Oom.dot (Int.ofNat 1) q1178 Oom.dotZ)))) _
                                                               (@Oom.Laws.L_leRow _ _ (@Oom.C.mul q544 _)) q1364
                                                             have q1366 := Oom.fuse_cancel _ _ _ _ _ _ q568 q1361 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1367 := Oom.fuse_both _ _ _ _ _ _ q1366 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                             have q1368 := Oom.fuse_pos _ _ _ _ _ _ q1367 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1365)
                                                             have q1369 := Oom.fuse_left _ _ _ _ _ _ q578 q1361 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             let q1370 := Oom.L (Nat.clog 2 q546)
                                                             have q1371 := Oom.fuse_cancel _ _ _ _ _ _ q1369 q1370 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1372 := Oom.fuse_both _ _ _ _ _ _ q1371 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1373 := Oom.fuse_neg _ _ _ _ _ _ q1372 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1368
                                                             have q1374 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1370 (Oom.dot (Int.ofNat 1) q1361 Oom.dotZ)))) _
                                                               (@Oom.Laws.L_leRow _ _ (@Oom.C.div q545 _)) q1373
                                                             have q1375 := Oom.fuse_cancel _ _ _ _ _ _ q568 q1370 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1376 := Oom.fuse_both _ _ _ _ _ _ q1375 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                             have q1377 := Oom.fuse_pos _ _ _ _ _ _ q1376 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1374)
                                                             have q1378 := Oom.fuse_left _ _ _ _ _ _ q578 q1370 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1379 := Oom.fuse_cancel _ _ _ _ _ _ q1378 (Oom.L (Nat.clog 2 c.P)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1380 := Oom.fuse_both _ _ _ _ _ _ q1379 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1381 := Oom.fuse_neg _ _ _ _ _ _ q1380 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1377
                                                             have q1382 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.P)) (Oom.dot
                                                               (Int.ofNat 1) q1370 Oom.dotZ)))) _ q1163 q1381
                                                             have q1383 := Oom.fuse_cancel _ _ _ _ _ _ q568 (Oom.L (Nat.clog 2 c.P)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1384 := Oom.fuse_both _ _ _ _ _ _ q1383 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                             have q1385 := Oom.fuse_pos _ _ _ _ _ _ q1384 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1382)
                                                             have q1386 := Oom.fuse_left _ _ _ _ _ _ q578 (Oom.L (Nat.clog 2 c.P)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1387 := Oom.fuse_cancel _ _ _ _ _ _ q1386 q1159 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1388 := Oom.fuse_both _ _ _ _ _ _ q1387 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1389 := Oom.fuse_neg _ _ _ _ _ _ q1388 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1385
                                                             have q1390 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1159 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.T)) Oom.dotZ))))
                                                               (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1159 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.P)) Oom.dotZ)))) _ (And.left q1068) q1162 q1389
                                                             have q1391 := Oom.fuse_cancel _ _ _ _ _ _ q568 q1159 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1392 := Oom.fuse_both _ _ _ _ _ _ q1391 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                             have q1393 := Oom.fuse_pos _ _ _ _ _ _ q1392 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1390)
                                                             have q1394 := Oom.fuse_left _ _ _ _ _ _ q578 q1159 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1395 := Oom.fuse_cancel _ _ _ _ _ _ q1394 (Oom.L (Nat.clog 2 (c.T * c.P))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1396 := Oom.fuse_both _ _ _ _ _ _ q1395 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                             have q1397 := Oom.fuse_neg _ _ _ _ _ _ q1396 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1393
                                                             have q1398 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (c.T * c.P))) (Oom.dot
                                                               (Int.ofNat 1) q1159 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ _)) q1397
                                                             have q1399 := Oom.fuse_cancel _ _ _ _ _ _ q568 (Oom.L (Nat.clog 2 (c.T * c.P))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1400 := Oom.fuse_both _ _ _ _ _ _ q1399 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1401 := Oom.fuse_pos _ _ _ _ _ _ q1400 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1398)
                                                             have q1402 := Oom.fuse_left _ _ _ _ _ _ q578 (Oom.L (Nat.clog 2 (c.T * c.P))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1403 := Oom.fuse_cancel _ _ _ _ _ _ q1402 (Oom.L (Nat.clog 2 c.E)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1404 := Oom.fuse_both _ _ _ _ _ _ q1403 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                             have q1405 := Oom.fuse_neg _ _ _ _ _ _ q1404 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1401
                                                             have q1406 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.E)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2
                                                               (c.T * c.P))) Oom.dotZ)))) _ q1067 q1405
                                                             have q1407 := Oom.fuse_cancel _ _ _ _ _ _ q568 (Oom.L (Nat.clog 2 c.E)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1408 := Oom.fuse_both _ _ _ _ _ _ q1407 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                             have q1409 := Oom.fuse_pos _ _ _ _ _ _ q1408 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1406)
                                                             have q1410 := Oom.fuse_left _ _ _ _ _ _ q578 (Oom.L (Nat.clog 2 c.E)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1411 := Oom.fuse_cancel _ _ _ _ _ _ q1410 (Oom.L q1065) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1412 := Oom.fuse_both _ _ _ _ _ _ q1411 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                             have q1413 := Oom.fuse_neg _ _ _ _ _ _ q1412 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1409
                                                             have q1414 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1065) (Oom.dot (Int.ofNat 1) (Oom.L
                                                               (Nat.clog 2 c.E)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.C.div c.E c.H)) q1413
                                                             have q1415 := Oom.fuse_cancel _ _ _ _ _ _ q568 (Oom.L q1065) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1416 := Oom.fuse_both _ _ _ _ _ _ q1415 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1417 := Oom.fuse_pos _ _ _ _ _ _ q1416 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1414)
                                                             let q1418 := Oom.L (q1065 + Nat.clog 2 q451)
                                                             have q1419 := Oom.fuse_left _ _ _ _ _ _ q578 (Oom.L q1065) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1420 := Oom.fuse_cancel _ _ _ _ _ _ q1419 q1418 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1421 := Oom.fuse_both _ _ _ _ _ _ q1420 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                             have q1422 := Oom.fuse_neg _ _ _ _ _ _ q1421 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1417
                                                             have q1423 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999)
                                                               (Int.ofNat 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998999999999999999999)
                                                             have q1424 := Oom.fuse_cancel _ _ _ _ _ _ q1423 (Oom.V c.M) (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998)
                                                               (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1425 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999998999999999999999999999999999999999999999999999999999998999999999999999998)
                                                             have q1426 := Oom.fuse_both _ _ _ _ _ _ q1424 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1425
                                                             have q1427 := Oom.fuse_pos _ _ _ _ _ _ q1426 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q1428 := Oom.fuse_both _ _ _ _ _ _ q1205 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                             have q1429 := Oom.fuse_pos _ _ _ _ _ _ q1428 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1427 q134
                                                             have q1430 := Oom.fuse_both _ _ _ _ _ _ q1201 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                             have q1431 := Oom.fuse_pos _ _ _ _ _ _ q1430 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1429 q149
                                                             have q1432 := Oom.fuse_both _ _ _ _ _ _ q1197 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                             have q1433 := Oom.fuse_pos _ _ _ _ _ _ q1432 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1431 q164
                                                             have q1434 := Oom.fuse_both _ _ _ _ _ _ q1192 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                             have q1435 := Oom.fuse_pos _ _ _ _ _ _ q1434 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1433 (Oom.FM.Forward.toHolds _ _ q1225)
                                                             let q1437 := Oom.L (Nat.clog 2 c.p * 8)
                                                             have q1439 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 c.p * 8))
                                                             have q1441 := fun (q1436 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1437 (Oom.dot (Int.ofNat 1) (Oom.L 8) q1235)))) (q1438 : Oom.Miss false
                                                               (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1437 Oom.dotZ))) => And.left q1439 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1437 _ _ _
                                                               (@Oom.Order.step _ _ q1234 _ _ q1235 rfl) rfl) q1436) q1438
                                                             have q1442 := Oom.fuse_left _ _ _ _ _ _ q1239 (Oom.L 8) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1443 := Oom.fuse_cancel _ _ _ _ _ _ q1442 q1437 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1444 := Oom.fuse_both _ _ _ _ _ _ q1443 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                             have q1445 := Oom.fuse_cancel _ _ _ _ _ _ q1245 (Oom.L 8) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1446 := Oom.fuse_both _ _ _ _ _ _ q1445 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1447 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 8) 3 (@Eq.refl Bool true)
                                                             have q1448 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 8) Oom.dotZ)) q1447
                                                             have q1449 := Oom.fuse_pos _ _ _ _ _ _ q1446 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1320 q1448
                                                             have q1450 := Oom.fuse_neg _ _ _ _ _ _ q1444 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1449
                                                             have q1451 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000063)
                                                             have q1452 := Oom.fuse_cancel _ _ _ _ _ _ q1451 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1453 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000062)
                                                             have q1454 := Oom.fuse_both _ _ _ _ _ _ q1452 Oom.dotU (Int.negSucc 62) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1453
                                                             have q1455 := Oom.fuse_pos _ _ _ _ _ _ q1454 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q1456 := Oom.fuse_right _ _ _ _ _ _ q60 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                             have q1457 := Oom.fuse_cancel _ _ _ _ _ _ q1456 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1458 := Oom.fuse_both _ _ _ _ _ _ q1457 Oom.dotU (Int.negSucc 62) (Int.ofNat 0) (Int.negSucc 62) (@Eq.refl ℤ (Int.negSucc 62))
                                                             have q1459 := Oom.fuse_pos _ _ _ _ _ _ q1458 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1455 q134
                                                             have q1460 := Oom.fuse_both _ _ _ _ _ _ q1285 Oom.dotU (Int.negSucc 3) (Int.negSucc 58) (Int.negSucc 62) rfl
                                                             have q1461 := Oom.fuse_pos _ _ _ _ _ _ q1460 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1459 q1284
                                                             have q1462 := Oom.fuse_cancel _ _ _ _ _ _ q1227 q1437 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1463 := Oom.fuse_both _ _ _ _ _ _ q1462 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                             have q1464 := Oom.fuse_neg _ _ _ _ _ _ q1463 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1461
                                                             have q1465 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1441 q1450 q1464)
                                                             have q1466 := Oom.fuse_cancel _ _ _ _ _ _ q1292 q1437 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1467 := Oom.fuse_both _ _ _ _ _ _ q1466 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1468 := Oom.fuse_pos _ _ _ _ _ _ q1467 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1465
                                                             let q1469 := Oom.L (Nat.clog 2 q451)
                                                             have q1470 := Oom.fuse_left _ _ _ _ _ _ q1227 q1437 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1471 := Oom.fuse_cancel _ _ _ _ _ _ q1470 q1469 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1472 := Oom.fuse_both _ _ _ _ _ _ q1471 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                             have q1473 := Oom.fuse_neg _ _ _ _ _ _ q1472 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1468
                                                             have q1474 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1469 (Oom.dot (Int.ofNat 1) q1437 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                               (Oom.C.pow c.p 8)) q1473
                                                             have q1475 := Oom.fuse_cancel _ _ _ _ _ _ q1186 q1469 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1476 := Oom.fuse_both _ _ _ _ _ _ q1475 Oom.dotU (Int.negSucc 1) (Int.ofNat 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q1477 := Oom.fuse_pos _ _ _ _ _ _ q1476 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1435 (Oom.FM.Forward.toHolds _ _ q1474)
                                                             have q1478 := Oom.fuse_left _ _ _ _ _ _ q578 q1469 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1479 := Oom.fuse_cancel _ _ _ _ _ _ q1478 q1418 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1480 := Oom.fuse_both _ _ _ _ _ _ q1479 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                             have q1481 := Oom.fuse_neg _ _ _ _ _ _ q1480 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1477
                                                             have q1482 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1418 (Oom.dot (Int.ofNat 1) (Oom.L q1065) Oom.dotZ)))) (Oom.Miss false
                                                               (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1418 (Oom.dot (Int.ofNat 1) q1469 Oom.dotZ)))) _ (And.left q1066) q1422 q1481
                                                             have q1483 := Oom.fuse_cancel _ _ _ _ _ _ q568 q1418 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1484 := Oom.fuse_both _ _ _ _ _ _ q1483 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                             have q1485 := Oom.fuse_pos _ _ _ _ _ _ q1484 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1482)
                                                             have q1486 := Oom.fuse_left _ _ _ _ _ _ q578 q1418 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             let q1487 := Oom.L (Nat.clog 2 q452)
                                                             have q1488 := Oom.fuse_cancel _ _ _ _ _ _ q1486 q1487 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1489 := Oom.fuse_both _ _ _ _ _ _ q1488 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                             have q1490 := Oom.fuse_neg _ _ _ _ _ _ q1489 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1485
                                                             have q1491 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1487 (Oom.dot (Int.ofNat 1) q1418 Oom.dotZ)))) _
                                                               (@Oom.Laws.L_leRow _ _ (@Oom.C.mul q450 q451)) q1490
                                                             have q1492 := Oom.fuse_cancel _ _ _ _ _ _ q568 q1487 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1493 := Oom.fuse_both _ _ _ _ _ _ q1492 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                             have q1494 := Oom.fuse_pos _ _ _ _ _ _ q1493 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1491)
                                                             have q1495 := Oom.fuse_left _ _ _ _ _ _ q578 q1487 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1496 := Oom.fuse_cancel _ _ _ _ _ _ q1495 (Oom.L (Nat.clog 2 (Nat.card I))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1497 := Oom.fuse_both _ _ _ _ _ _ q1496 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                             have q1498 := Oom.fuse_neg _ _ _ _ _ _ q1497 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1494
                                                             have q1499 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (Nat.card I))) (Oom.dot
                                                               (Int.ofNat 1) q1487 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.Push.cLog _ q452 bases)) q1498
                                                             have q1500 := Oom.fuse_cancel _ _ _ _ _ _ q568 (Oom.L (Nat.clog 2 (Nat.card I))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1501 := Oom.fuse_both _ _ _ _ _ _ q1500 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                             have q1502 := Oom.fuse_pos _ _ _ _ _ _ q1501 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1499)
                                                             have q1503 := Oom.fuse_left _ _ _ _ _ _ q578 (Oom.L (Nat.clog 2 (Nat.card I))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1504 := Oom.fuse_cancel _ _ _ _ _ _ q1503 q1061 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1505 := Oom.fuse_both _ _ _ _ _ _ q1504 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                             have q1506 := Oom.fuse_neg _ _ _ _ _ _ q1505 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1502
                                                             have q1507 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1061 (Oom.dot (Int.ofNat 1) q1051 Oom.dotZ)))) (Oom.Miss false
                                                               (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1061 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (Nat.card I))) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _
                                                               (@Eq.refl ℕ q1022)) q1064 q1506
                                                             have q1508 := Oom.fuse_cancel _ _ _ _ _ _ q568 q1061 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1509 := Oom.fuse_both _ _ _ _ _ _ q1508 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                             have q1510 := Oom.fuse_pos _ _ _ _ _ _ q1509 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1507)
                                                             have q1511 := Oom.fuse_left _ _ _ _ _ _ q578 q1061 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             let q1512 := Oom.L (q1022 + 1)
                                                             have q1513 := Oom.fuse_cancel _ _ _ _ _ _ q1511 q1512 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1514 := Oom.fuse_both _ _ _ _ _ _ q1513 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                             have q1515 := Oom.fuse_neg _ _ _ _ _ _ q1514 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1510
                                                             have q1516 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003)
                                                             have q1517 := Oom.fuse_cancel _ _ _ _ _ _ q1516 (Oom.V c.M) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                               (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1518 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002)
                                                             have q1519 := Oom.fuse_both _ _ _ _ _ _ q1517 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1518
                                                             have q1520 := Oom.fuse_pos _ _ _ _ _ _ q1519 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q1521 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
                                                             have q1522 := Oom.fuse_pos _ _ _ _ _ _ q1521 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1520 q134
                                                             have q1523 := Oom.fuse_both _ _ _ _ _ _ q624 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
                                                             have q1524 := Oom.fuse_pos _ _ _ _ _ _ q1523 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1522 q149
                                                             have q1525 := Oom.fuse_both _ _ _ _ _ _ q620 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
                                                             have q1526 := Oom.fuse_pos _ _ _ _ _ _ q1525 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1524 q164
                                                             have q1527 := Oom.fuse_cancel _ _ _ _ _ _ q653 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1528 := Oom.fuse_both _ _ _ _ _ _ q1527 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
                                                             have q1529 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                                             have q1530 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q1529
                                                             have q1531 := Oom.fuse_pos _ _ _ _ _ _ q1528 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1526 q1530
                                                             have q1532 := Oom.fuse_cancel _ _ _ _ _ _ q1017 q1512 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1533 := Oom.fuse_both _ _ _ _ _ _ q1532 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                             have q1534 := Oom.fuse_neg _ _ _ _ _ _ q1533 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1531
                                                             have q1535 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1512 (Oom.dot (Int.ofNat 1) q1061 Oom.dotZ)))) (Oom.Miss false
                                                               (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1512 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q1023 q1515 q1534
                                                             have q1536 := Oom.fuse_cancel _ _ _ _ _ _ q568 q1512 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1537 := Oom.fuse_both _ _ _ _ _ _ q1536 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                                             have q1538 := Oom.fuse_pos _ _ _ _ _ _ q1537 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1535)
                                                             have q1539 := Oom.fuse_left _ _ _ _ _ _ q578 q1512 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             let q1540 := Oom.L q207
                                                             have q1541 := Oom.fuse_cancel _ _ _ _ _ _ q1539 q1540 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1542 := Oom.fuse_both _ _ _ _ _ _ q1541 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                             have q1543 := Oom.fuse_neg _ _ _ _ _ _ q1542 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1538
                                                             have q1544 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1540 (Oom.dot (Int.ofNat 1) q1512 Oom.dotZ)))) _
                                                               (@Oom.Laws.L_leRow q207 _ (@Oom.C.add q3 _)) q1543
                                                             have q1545 := Oom.fuse_cancel _ _ _ _ _ _ q568 q1540 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1546 := Oom.fuse_both _ _ _ _ _ _ q1545 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                                             have q1547 := Oom.fuse_pos _ _ _ _ _ _ q1546 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1544)
                                                             have q1548 := Oom.fuse_left _ _ _ _ _ _ q578 q1540 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1549 := Oom.fuse_cancel _ _ _ _ _ _ q1548 q987 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1550 := Oom.fuse_both _ _ _ _ _ _ q1549 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                             have q1551 := Oom.fuse_neg _ _ _ _ _ _ q1550 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1547
                                                             have q1552 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q987 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false
                                                               (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q987 (Oom.dot (Int.ofNat 1) q1540 Oom.dotZ)))) _ q991 q1020 q1551
                                                             have q1553 := Oom.fuse_cancel _ _ _ _ _ _ q568 q987 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1554 := Oom.fuse_both _ _ _ _ _ _ q1553 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                                                             have q1555 := Oom.fuse_pos _ _ _ _ _ _ q1554 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1552)
                                                             have q1556 := Oom.fuse_neg _ _ _ _ _ _ q990 rfl rfl rfl false false q1555
                                                             have q1557 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000) (Int.ofNat 1)
                                                             have q1558 := Oom.fuse_right _ _ _ _ _ _ q1557 q20 (Int.negSucc 999999999999999999) (Int.negSucc 19999999999999999999999) rfl
                                                             have q1559 := Oom.fuse_cancel _ _ _ _ _ _ q1558 q22 (Int.negSucc 19999) (Int.ofNat 1) rfl
                                                             have q1560 := Oom.fuse_both _ _ _ _ _ _ q1559 Oom.dotU (Int.negSucc 10) (Int.ofNat 0) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
                                                             have q1561 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000000) (Int.ofNat 1)
                                                             have q1562 := Oom.fuse_right _ _ _ _ _ _ q1561 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 19999999999999999999999999999999999999999) rfl
                                                             have q1563 := Oom.fuse_cancel _ _ _ _ _ _ q1562 q20 (Int.negSucc 19999999999999999999999) (Int.ofNat 1) rfl
                                                             have q1564 := Oom.fuse_both _ _ _ _ _ _ q1563 Oom.dotU (Int.negSucc 10) (Int.ofNat 0) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
                                                             have q1565 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000000000000000000000000) (Int.ofNat 1)
                                                             have q1566 := Oom.fuse_right _ _ _ _ _ _ q1565 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 19999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                             have q1567 := Oom.fuse_cancel _ _ _ _ _ _ q1566 (Oom.V c.dS) (Int.negSucc 19999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1568 := Oom.fuse_both _ _ _ _ _ _ q1567 Oom.dotU (Int.negSucc 10) (Int.ofNat 0) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
                                                             have q1569 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011)
                                                             have q1570 := Oom.fuse_cancel _ _ _ _ _ _ q1569 (Oom.V c.M) (Int.negSucc 19999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                               (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1571 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010)
                                                             have q1572 := Oom.fuse_both _ _ _ _ _ _ q1570 Oom.dotU (Int.negSucc 10) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1571
                                                             have q1573 := Oom.fuse_pos _ _ _ _ _ _ q1572 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q1574 := Oom.fuse_pos _ _ _ _ _ _ q1568 rfl rfl rfl true _ q1573 q134
                                                             have q1575 := Oom.fuse_pos _ _ _ _ _ _ q1564 rfl rfl rfl true _ q1574 q149
                                                             have q1576 := Oom.fuse_pos _ _ _ _ _ _ q1560 rfl rfl rfl true _ q1575 q164
                                                             have q1577 := Oom.fuse_right _ _ _ _ _ _ q19 q22 (Int.ofNat 20000) (Int.negSucc 19999) rfl
                                                             have q1578 := Oom.fuse_cancel _ _ _ _ _ _ q1577 q237 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1579 := Oom.fuse_both _ _ _ _ _ _ q1578 Oom.dotU (Int.negSucc 0) (Int.ofNat 10) (Int.negSucc 10) rfl
                                                             have q1580 := Oom.fuse_neg _ _ _ _ _ _ q1579 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1576
                                                             have q1581 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q237 (Oom.dot (Int.ofNat 2) q987 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                               (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q237 Oom.dotZ))) _ q984 q1556 q1580
                                                             have q1582 := Oom.fuse_pos _ _ _ _ _ _ q256 rfl rfl rfl true _ q983 (Oom.FM.Forward.toHolds _ _ q1581)
                                                             have q1583 := Oom.fuse_neg _ _ _ _ _ _ q249 rfl rfl rfl false false q1582
                                                             have q1584 := Oom.fuse_left _ _ _ _ _ _ q222 q22 (Int.negSucc 30007) (Int.negSucc 30007) rfl
                                                             have q1585 := Oom.fuse_left _ _ _ _ _ _ q1584 q24 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                             have q1586 := Oom.fuse_both _ _ _ _ _ _ q1585 q26 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                                                             have q1587 := Oom.fuse_cancel _ _ _ _ _ _ q1586 q28 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1588 := Oom.fuse_both _ _ _ _ _ _ q1587 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) rfl
                                                             have q1589 := Oom.fuse_left _ _ _ _ _ _ q297 q22 (Int.negSucc 30007) (Int.negSucc 30007) rfl
                                                             have q1590 := Oom.fuse_both _ _ _ _ _ _ q1589 q24 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                                                             have q1591 := Oom.fuse_cancel _ _ _ _ _ _ q1590 q26 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1592 := Oom.fuse_both _ _ _ _ _ _ q1591 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
                                                             have q1593 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000030008) (Int.ofNat 1)
                                                             have q1594 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000030007999999999999999995)
                                                             have q1595 := Oom.fuse_both _ _ _ _ _ _ q1593 q20 (Int.ofNat 4) (Int.negSucc 999999999999999999)
                                                               (Int.negSucc 1000000000000000000999999999999999990000000000000030007999999999999999995) q1594
                                                             have q1596 := Oom.fuse_cancel _ _ _ _ _ _ q1595 q22 (Int.negSucc 1000000000000000000999999999999999990000000000000030007) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1597 := Oom.fuse_both _ _ _ _ _ _ q1596 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
                                                             have q1598 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000030007999999999999999996) (Int.ofNat 1)
                                                             have q1599 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000030007999999999999999995999999999999999999)
                                                             have q1600 := Oom.fuse_right _ _ _ _ _ _ q1598 (Oom.V c.dS) (Int.negSucc 999999999999999999)
                                                               (Int.negSucc 1000000000000000000999999999999999990000000000000030007999999999999999995999999999999999999) q1599
                                                             have q1601 := Oom.fuse_cancel _ _ _ _ _ _ q1600 q20 (Int.negSucc 1000000000000000000999999999999999990000000000000030007999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ
                                                               (Int.ofNat 0))
                                                             have q1602 := Oom.fuse_both _ _ _ _ _ _ q1601 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
                                                             have q1603 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000030007999999999999999996000000000000000000) (Int.ofNat 1)
                                                             have q1604 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000030007999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             have q1605 := Oom.fuse_right _ _ _ _ _ _ q1603 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 1000000000000000000999999999999999990000000000000030007999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q1604
                                                             have q1606 := Oom.fuse_cancel _ _ _ _ _ _ q1605 (Oom.V c.dS) (Int.negSucc 1000000000000000000999999999999999990000000000000030007999999999999999995999999999999999999)
                                                               (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1607 := Oom.fuse_both _ _ _ _ _ _ q1606 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
                                                             have q1608 := Oom.fuse_nil (Int.ofNat 1)
                                                               (Int.ofNat 1000000000000000000999999999999999990000000000000030007999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 1000000000000000000999999999999999990000000000000030007999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077)
                                                             have q1609 := Oom.fuse_cancel _ _ _ _ _ _ q1608 (Oom.V c.M)
                                                               (Int.negSucc 1000000000000000000999999999999999990000000000000030007999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                               (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1610 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000030007999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076)
                                                             have q1611 := Oom.fuse_both _ _ _ _ _ _ q1609 Oom.dotU (Int.negSucc 76) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1610
                                                             have q1612 := Oom.fuse_pos _ _ _ _ _ _ q1611 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q1613 := Oom.fuse_pos _ _ _ _ _ _ q1607 rfl rfl rfl true _ q1612 q134
                                                             have q1614 := Oom.fuse_pos _ _ _ _ _ _ q1602 rfl rfl rfl true _ q1613 q149
                                                             have q1615 := Oom.fuse_pos _ _ _ _ _ _ q1597 rfl rfl rfl true _ q1614 q164
                                                             have q1616 := Oom.fuse_both _ _ _ _ _ _ q303 q22 (Int.negSucc 30007) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000030007) rfl
                                                             have q1617 := Oom.fuse_cancel _ _ _ _ _ _ q1616 q24 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1618 := Oom.fuse_both _ _ _ _ _ _ q1617 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
                                                             have q1619 := Oom.fuse_pos _ _ _ _ _ _ q1618 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1615 q343
                                                             have q1620 := Oom.fuse_pos _ _ _ _ _ _ q1592 rfl rfl rfl true _ q1619 q358
                                                             have q1621 := Oom.fuse_pos _ _ _ _ _ _ q1588 rfl rfl rfl true _ q1620 q373
                                                             have q1622 := Oom.fuse_cancel _ _ _ _ _ _ q245 q214 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1623 := Oom.fuse_both _ _ _ _ _ _ q1622 Oom.dotU (Int.negSucc 0) (Int.ofNat 76) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
                                                             have q1624 := Oom.fuse_neg _ _ _ _ _ _ q1623 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1621
                                                             have q1625 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q241 q1583 q1624)
                                                             have q1626 := Oom.fuse_pos _ _ _ _ _ _ q235 rfl rfl rfl true _ Oom.miss_zero q1625
                                                             have q1627 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q211))
                                                             have q1628 := Oom.fuse_left _ _ _ _ _ _ q578 q987 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1629 := Oom.fuse_cancel _ _ _ _ _ _ q1628 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1630 := Oom.fuse_both _ _ _ _ _ _ q1629 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                             have q1631 := Oom.fuse_neg _ _ _ _ _ _ q1630 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1555
                                                             have q1632 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q6))
                                                             have q1633 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 9488)
                                                             have q1634 := Oom.fuse_both _ _ _ _ _ _ q1633 q22 (Int.negSucc 9999) (Int.ofNat 512) (Int.negSucc 0) rfl
                                                             let q1635 := Oom.L (width (Fin q5 → Bool))
                                                             have q1636 := Oom.fuse_cancel _ _ _ _ _ _ q1634 q1635 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1637 := Oom.fuse_both _ _ _ _ _ _ q1636 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q1639 := @width_pi _ _ _ (@Finite.of_fintype (Fin q5) (Fin.fintype q5)) (fun (q1638 : Fin q5) => instFinitePinBool)
                                                             have q1640 := Oom.fuse_right _ _ _ _ _ _ q19 q22 (Int.ofNat 512) (Int.negSucc 511) rfl
                                                             have q1641 := @Finite.of_fintype (Fin q5) (Fin.fintype q5)
                                                             have q1642 := Oom.fuse_left _ _ _ _ _ _ q1640 (Oom.L (tally fun (i : Fin q5) => width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1643 := Oom.fuse_cancel _ _ _ _ _ _ q1642 q1635 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1644 := Oom.fuse_both _ _ _ _ _ _ q1643 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1645 := @Eq.refl ℕ (@Finset.sum (Fin q5) ℕ _ (@univ (Fin q5) (Fintype.ofFinite (Fin q5))) (fun i => width Bool))
                                                             have q1646 := Oom.eq_le (tally fun (i : Fin q5) => width Bool) _ q1645
                                                             let q1648 := Oom.L (Nat.card (Fin q5) * peak fun (i : Fin q5) => width Bool)
                                                             have q1651 := fun (q1647 : Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q1648 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (peak fun
                                                               (i : Fin q5) => width Bool)) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (Nat.card (Fin q5))) Oom.dotZ))))) (q1649 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                               (Int.negSucc 0) q1648 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1648 _ _ _
                                                               (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1647) q1649
                                                             have q1652 := Oom.fuse_left _ _ _ _ _ _ q1640 (Oom.L (Nat.card (Fin q5))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1653 := Oom.fuse_left _ _ _ _ _ _ q1652 (Oom.L (peak fun (i : Fin q5) => width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1654 := Oom.fuse_cancel _ _ _ _ _ _ q1653 q1648 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1655 := Oom.fuse_both _ _ _ _ _ _ q1654 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1656 := Oom.fuse_left _ _ _ _ _ _ q60 q22 (Int.negSucc 511) (Int.negSucc 511) rfl
                                                             have q1657 := Oom.fuse_left _ _ _ _ _ _ q1656 (Oom.L (Nat.card (Fin q5))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1658 := Oom.fuse_cancel _ _ _ _ _ _ q1657 (Oom.L (peak fun (i : Fin q5) => width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1659 := Oom.fuse_both _ _ _ _ _ _ q1658 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1660 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q5))
                                                             have q1661 := Oom.Laws.L_leRow _ _ (Oom.eq_le q5 _ (@Eq.refl ℕ (c.p ^ shield 512)))
                                                             have q1662 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 512)) _ (shield_eq 512) (@Eq.refl Bool true)
                                                             have q1663 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 512)
                                                             have q1664 := Oom.fuse_right _ _ _ _ _ _ q1663 q22 (Int.ofNat 512) (Int.negSucc 0) rfl
                                                             have q1665 := Oom.fuse_left _ _ _ _ _ _ q1664 q597 (Int.ofNat 512) (Int.ofNat 1) rfl
                                                             let q1666 := Oom.L (c.p ^ shield 512)
                                                             have q1667 := Oom.fuse_cancel _ _ _ _ _ _ q1665 q1666 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1668 := Oom.fuse_both _ _ _ _ _ _ q1667 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q1669 := Oom.fuse_neg _ _ _ _ _ _ q1668 rfl rfl rfl false false q616
                                                             have q1670 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 512) (Int.ofNat 1)
                                                             have q1671 := Oom.fuse_right _ _ _ _ _ _ q1670 q20 (Int.negSucc 999999999999999999) (Int.negSucc 511999999999999999999) rfl
                                                             have q1672 := Oom.fuse_cancel _ _ _ _ _ _ q1671 q22 (Int.negSucc 511) (Int.ofNat 1) rfl
                                                             have q1673 := Oom.fuse_both _ _ _ _ _ _ q1672 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1674 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 512000000000000000000) (Int.ofNat 1)
                                                             have q1675 := Oom.fuse_right _ _ _ _ _ _ q1674 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 511999999999999999999999999999999999999) rfl
                                                             have q1676 := Oom.fuse_cancel _ _ _ _ _ _ q1675 q20 (Int.negSucc 511999999999999999999) (Int.ofNat 1) rfl
                                                             have q1677 := Oom.fuse_both _ _ _ _ _ _ q1676 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1678 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 512000000000000000000000000000000000000) (Int.ofNat 1)
                                                             have q1679 := Oom.fuse_right _ _ _ _ _ _ q1678 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 511999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                             have q1680 := Oom.fuse_cancel _ _ _ _ _ _ q1679 (Oom.V c.dS) (Int.negSucc 511999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1681 := Oom.fuse_both _ _ _ _ _ _ q1680 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1682 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q1683 := Oom.fuse_cancel _ _ _ _ _ _ q1682 (Oom.V c.M) (Int.negSucc 511999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                               (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1684 := @Eq.refl ℤ (Int.negSucc 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             have q1685 := Oom.fuse_both _ _ _ _ _ _ q1683 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1684
                                                             have q1686 := Oom.fuse_pos _ _ _ _ _ _ q1685 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q1687 := Oom.fuse_pos _ _ _ _ _ _ q1681 rfl rfl rfl true _ q1686 q134
                                                             have q1688 := Oom.fuse_pos _ _ _ _ _ _ q1677 rfl rfl rfl true _ q1687 q149
                                                             have q1689 := Oom.fuse_pos _ _ _ _ _ _ q1673 rfl rfl rfl true _ q1688 q164
                                                             have q1690 := Oom.fuse_cancel _ _ _ _ _ _ q1640 q1666 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1691 := Oom.fuse_both _ _ _ _ _ _ q1690 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q1692 := Oom.fuse_neg _ _ _ _ _ _ q1691 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1689
                                                             have q1693 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1666 (Oom.dot (Int.ofNat 512) q597 Oom.dotZ)))) (Oom.Miss false
                                                               (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1666 Oom.dotZ))) _ q1662 q1669 q1692
                                                             have q1694 := Oom.fuse_cancel _ _ _ _ _ _ q60 q22 (Int.negSucc 511) (Int.ofNat 512) rfl
                                                             have q1695 := Oom.fuse_cancel _ _ _ _ _ _ q1694 q1666 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1696 := Oom.fuse_both _ _ _ _ _ _ q1695 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q1697 := Oom.fuse_pos _ _ _ _ _ _ q1696 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1693)
                                                             have q1698 := Oom.fuse_left _ _ _ _ _ _ q1640 q1666 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1699 := Oom.fuse_cancel _ _ _ _ _ _ q1698 (Oom.L q5) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1700 := Oom.fuse_both _ _ _ _ _ _ q1699 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1701 := Oom.fuse_neg _ _ _ _ _ _ q1700 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1697
                                                             have q1702 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q5) (Oom.dot (Int.ofNat 1) q1666 Oom.dotZ)))) _ q1661 q1701
                                                             have q1703 := Oom.fuse_cancel _ _ _ _ _ _ q1694 (Oom.L q5) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1704 := Oom.fuse_both _ _ _ _ _ _ q1703 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q1705 := Oom.fuse_pos _ _ _ _ _ _ q1704 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1702)
                                                             have q1706 := Oom.fuse_left _ _ _ _ _ _ q1640 (Oom.L q5) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1707 := Oom.fuse_cancel _ _ _ _ _ _ q1706 (Oom.L (Nat.card (Fin q5))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1708 := Oom.fuse_both _ _ _ _ _ _ q1707 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1709 := Oom.fuse_neg _ _ _ _ _ _ q1708 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1705
                                                             have q1710 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin q5))) (Oom.dot (Int.ofNat 1)
                                                               (Oom.L q5) Oom.dotZ)))) _ q1660 q1709
                                                             have q1711 := Oom.fuse_cancel _ _ _ _ _ _ q1694 (Oom.L (Nat.card (Fin q5))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1712 := Oom.fuse_both _ _ _ _ _ _ q1711 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q1713 := Oom.fuse_pos _ _ _ _ _ _ q1712 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1710)
                                                             have q1715 := peak_le (fun (q1714 : Fin q5) => Nat.le_refl (width Bool))
                                                             have q1716 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1717 := Oom.fuse_both _ _ _ _ _ _ q1716 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q1718 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1719 := Oom.fuse_cancel _ _ _ _ _ _ q1718 (Oom.L (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1720 := Oom.fuse_both _ _ _ _ _ _ q1719 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q1721 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1722 := Oom.fuse_both _ _ _ _ _ _ q1721 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q1723 := Oom.fuse_pos _ _ _ _ _ _ q1722 rfl rfl rfl true _ Oom.miss_zero q1530
                                                             have q1724 := Oom.fuse_neg _ _ _ _ _ _ q1720 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1723
                                                             have q1725 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _
                                                               (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_bool)) q1724
                                                             have q1726 := Oom.fuse_pos _ _ _ _ _ _ q1717 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1725)
                                                             have q1727 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1728 := Oom.fuse_cancel _ _ _ _ _ _ q1727 (Oom.L (peak fun (i : Fin q5) => width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1729 := Oom.fuse_both _ _ _ _ _ _ q1728 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q1730 := Oom.fuse_neg _ _ _ _ _ _ q1729 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1726
                                                             have q1731 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Fin q5) => width Bool))
                                                               (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1715) q1730
                                                             have q1732 := Oom.fuse_pos _ _ _ _ _ _ q1659 rfl rfl rfl true _ q1713 (Oom.FM.Forward.toHolds _ _ q1731)
                                                             have q1733 := Oom.fuse_neg _ _ _ _ _ _ q1655 rfl rfl rfl false false q1732
                                                             have q1734 := Oom.FM.Forward.lift2 _ _ _ q1651 q1733 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q1640 q1648 _ _ (@Eq.refl ℤ
                                                               (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1689)
                                                             have q1735 := Oom.fuse_cancel _ _ _ _ _ _ q1694 q1648 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1736 := Oom.fuse_both _ _ _ _ _ _ q1735 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q1737 := Oom.fuse_pos _ _ _ _ _ _ q1736 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1734)
                                                             have q1738 := Oom.fuse_left _ _ _ _ _ _ q1640 q1648 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1739 := Oom.fuse_cancel _ _ _ _ _ _ q1738 (@Oom.L (@Finset.sum (Fin q5) ℕ _ (@univ (Fin q5) (Fintype.ofFinite (Fin q5))) (fun i => width Bool))) (Int.negSucc 0)
                                                               (Int.negSucc 0) rfl
                                                             have q1740 := Oom.fuse_both _ _ _ _ _ _ q1739 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1741 := Oom.fuse_neg _ _ _ _ _ _ q1740 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1737
                                                             have q1742 := @Oom.sum_bound (Fin q5) (Fintype.ofFinite (Fin q5)) (fun i => width Bool)
                                                             have q1743 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin q5) ℕ _ (@univ (Fin q5) (Fintype.ofFinite
                                                               (Fin q5))) (fun i => width Bool))) (Oom.dot (Int.ofNat 1) q1648 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1742) q1741
                                                             have q1744 := Oom.fuse_cancel _ _ _ _ _ _ q1694 (@Oom.L (@Finset.sum (Fin q5) ℕ _ (@univ (Fin q5) (Fintype.ofFinite (Fin q5))) (fun i => width Bool))) (Int.ofNat 1)
                                                               (Int.negSucc 0) rfl
                                                             have q1745 := Oom.fuse_both _ _ _ _ _ _ q1744 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q1746 := Oom.fuse_pos _ _ _ _ _ _ q1745 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1743)
                                                             have q1747 := Oom.fuse_left _ _ _ _ _ _ q1640 (@Oom.L (@Finset.sum (Fin q5) ℕ _ (@univ (Fin q5) (Fintype.ofFinite (Fin q5))) (fun i => width Bool))) (Int.ofNat 1)
                                                               (Int.ofNat 1) rfl
                                                             have q1748 := Oom.fuse_cancel _ _ _ _ _ _ q1747 (Oom.L (tally fun (i : Fin q5) => width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1749 := Oom.fuse_both _ _ _ _ _ _ q1748 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1750 := Oom.fuse_neg _ _ _ _ _ _ q1749 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1746
                                                             have q1751 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : Fin q5) => width Bool)) (@Oom.dot
                                                               (Int.ofNat 1) (@Oom.L (@Finset.sum (Fin q5) ℕ _ (@univ (Fin q5) (Fintype.ofFinite (Fin q5))) (fun i => width Bool))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1646) q1750
                                                             have q1752 := Oom.fuse_cancel _ _ _ _ _ _ q1694 (Oom.L (tally fun (i : Fin q5) => width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1753 := Oom.fuse_both _ _ _ _ _ _ q1752 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q1754 := Oom.fuse_pos _ _ _ _ _ _ q1753 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1751)
                                                             have q1755 := Oom.fuse_neg _ _ _ _ _ _ q1644 rfl rfl rfl false false q1754
                                                             have q1756 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q1635 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L
                                                               (tally fun (i : Fin q5) => width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1639)) q1755
                                                             have q1757 := Oom.fuse_pos _ _ _ _ _ _ q1637 rfl rfl rfl true _ q1042 (Oom.FM.Forward.toHolds _ _ q1756)
                                                             have q1758 := Oom.fuse_left _ _ _ _ _ _ q578 q1635 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             let q1759 := Oom.L q6
                                                             have q1760 := Oom.fuse_cancel _ _ _ _ _ _ q1758 q1759 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1761 := Oom.fuse_both _ _ _ _ _ _ q1760 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1762 := Oom.fuse_neg _ _ _ _ _ _ q1761 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1757
                                                             have q1763 := Oom.fuse_cancel _ _ _ _ _ _ q1167 q1759 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1764 := Oom.fuse_both _ _ _ _ _ _ q1763 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1765 := Oom.fuse_neg _ _ _ _ _ _ q1764 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1172
                                                             have q1766 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1759 (Oom.dot (Int.ofNat 1) q573 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                               (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1759 (Oom.dot (Int.ofNat 1) q1635 Oom.dotZ)))) _ q1632 q1765 q1762
                                                             have q1767 := Oom.fuse_cancel _ _ _ _ _ _ q1056 q1759 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1768 := Oom.fuse_both _ _ _ _ _ _ q1767 Oom.dotU (Int.negSucc 4) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1769 := Oom.fuse_pos _ _ _ _ _ _ q1768 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl)
                                                               (Oom.FM.Forward.toHolds _ _ q1766)
                                                             have q1770 := Oom.fuse_left _ _ _ _ _ _ q578 q1759 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1771 := Oom.fuse_cancel _ _ _ _ _ _ q1770 q213 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1772 := Oom.fuse_both _ _ _ _ _ _ q1771 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                             have q1773 := Oom.fuse_neg _ _ _ _ _ _ q1772 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1769
                                                             have q1774 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q213 (Oom.dot (Int.ofNat 1) q987 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                               (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q213 (Oom.dot (Int.ofNat 1) q1759 Oom.dotZ)))) _ q1627 q1631 q1773
                                                             have q1775 := Oom.fuse_pos _ _ _ _ _ _ q229 rfl rfl rfl true _ q1626 (Oom.FM.Forward.toHolds _ _ q1774)
                                                             have q1776 := Oom.fuse_neg _ _ _ _ _ _ q221 rfl rfl rfl false false q1775
                                                             have q1777 := Oom.fuse_left _ _ _ _ _ _ q222 q22 (Int.negSucc 40007) (Int.negSucc 40007) rfl
                                                             have q1778 := Oom.fuse_left _ _ _ _ _ _ q1777 q24 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                             have q1779 := Oom.fuse_both _ _ _ _ _ _ q1778 q26 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                                                             have q1780 := Oom.fuse_cancel _ _ _ _ _ _ q1779 q28 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1781 := Oom.fuse_both _ _ _ _ _ _ q1780 Oom.dotU (Int.negSucc 82) (Int.ofNat 0) (Int.negSucc 82) rfl
                                                             have q1782 := Oom.fuse_left _ _ _ _ _ _ q297 q22 (Int.negSucc 40007) (Int.negSucc 40007) rfl
                                                             have q1783 := Oom.fuse_both _ _ _ _ _ _ q1782 q24 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                                                             have q1784 := Oom.fuse_cancel _ _ _ _ _ _ q1783 q26 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1785 := Oom.fuse_both _ _ _ _ _ _ q1784 Oom.dotU (Int.negSucc 82) (Int.ofNat 0) (Int.negSucc 82) (@Eq.refl ℤ (Int.negSucc 82))
                                                             have q1786 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000040008) (Int.ofNat 1)
                                                             have q1787 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000040007999999999999999995)
                                                             have q1788 := Oom.fuse_both _ _ _ _ _ _ q1786 q20 (Int.ofNat 4) (Int.negSucc 999999999999999999)
                                                               (Int.negSucc 1000000000000000000999999999999999990000000000000040007999999999999999995) q1787
                                                             have q1789 := Oom.fuse_cancel _ _ _ _ _ _ q1788 q22 (Int.negSucc 1000000000000000000999999999999999990000000000000040007) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1790 := Oom.fuse_both _ _ _ _ _ _ q1789 Oom.dotU (Int.negSucc 82) (Int.ofNat 0) (Int.negSucc 82) (@Eq.refl ℤ (Int.negSucc 82))
                                                             have q1791 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000040007999999999999999996) (Int.ofNat 1)
                                                             have q1792 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000040007999999999999999995999999999999999999)
                                                             have q1793 := Oom.fuse_right _ _ _ _ _ _ q1791 (Oom.V c.dS) (Int.negSucc 999999999999999999)
                                                               (Int.negSucc 1000000000000000000999999999999999990000000000000040007999999999999999995999999999999999999) q1792
                                                             have q1794 := Oom.fuse_cancel _ _ _ _ _ _ q1793 q20 (Int.negSucc 1000000000000000000999999999999999990000000000000040007999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ
                                                               (Int.ofNat 0))
                                                             have q1795 := Oom.fuse_both _ _ _ _ _ _ q1794 Oom.dotU (Int.negSucc 82) (Int.ofNat 0) (Int.negSucc 82) (@Eq.refl ℤ (Int.negSucc 82))
                                                             have q1796 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000040007999999999999999996000000000000000000) (Int.ofNat 1)
                                                             have q1797 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000040007999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             have q1798 := Oom.fuse_right _ _ _ _ _ _ q1796 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 1000000000000000000999999999999999990000000000000040007999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q1797
                                                             have q1799 := Oom.fuse_cancel _ _ _ _ _ _ q1798 (Oom.V c.dS) (Int.negSucc 1000000000000000000999999999999999990000000000000040007999999999999999995999999999999999999)
                                                               (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1800 := Oom.fuse_both _ _ _ _ _ _ q1799 Oom.dotU (Int.negSucc 82) (Int.ofNat 0) (Int.negSucc 82) (@Eq.refl ℤ (Int.negSucc 82))
                                                             have q1801 := Oom.fuse_nil (Int.ofNat 1)
                                                               (Int.ofNat 1000000000000000000999999999999999990000000000000040007999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 1000000000000000000999999999999999990000000000000040007999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083)
                                                             have q1802 := Oom.fuse_cancel _ _ _ _ _ _ q1801 (Oom.V c.M)
                                                               (Int.negSucc 1000000000000000000999999999999999990000000000000040007999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                               (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1803 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000040007999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082)
                                                             have q1804 := Oom.fuse_both _ _ _ _ _ _ q1802 Oom.dotU (Int.negSucc 82) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1803
                                                             have q1805 := Oom.fuse_pos _ _ _ _ _ _ q1804 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q1806 := Oom.fuse_pos _ _ _ _ _ _ q1800 rfl rfl rfl true _ q1805 q134
                                                             have q1807 := Oom.fuse_pos _ _ _ _ _ _ q1795 rfl rfl rfl true _ q1806 q149
                                                             have q1808 := Oom.fuse_pos _ _ _ _ _ _ q1790 rfl rfl rfl true _ q1807 q164
                                                             have q1809 := Oom.fuse_both _ _ _ _ _ _ q303 q22 (Int.negSucc 40007) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000040007) rfl
                                                             have q1810 := Oom.fuse_cancel _ _ _ _ _ _ q1809 q24 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1811 := Oom.fuse_both _ _ _ _ _ _ q1810 Oom.dotU (Int.negSucc 82) (Int.ofNat 0) (Int.negSucc 82) (@Eq.refl ℤ (Int.negSucc 82))
                                                             have q1812 := Oom.fuse_pos _ _ _ _ _ _ q1811 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1808 q343
                                                             have q1813 := Oom.fuse_pos _ _ _ _ _ _ q1785 rfl rfl rfl true _ q1812 q358
                                                             have q1814 := Oom.fuse_pos _ _ _ _ _ _ q1781 rfl rfl rfl true _ q1813 q373
                                                             have q1815 := Oom.fuse_cancel _ _ _ _ _ _ q170 q212 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1816 := Oom.fuse_both _ _ _ _ _ _ q1815 Oom.dotU (Int.negSucc 0) (Int.ofNat 82) (Int.negSucc 82) (@Eq.refl ℤ (Int.negSucc 82))
                                                             have q1817 := Oom.fuse_neg _ _ _ _ _ _ q1816 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1814
                                                             have q1818 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q217 q1776 q1817)
                                                             have q1819 := Oom.fuse_cancel _ _ _ _ _ _ q179 q212 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1820 := Oom.fuse_both _ _ _ _ _ _ q1819 Oom.dotU (Int.negSucc 81) (Int.ofNat 82) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1821 := Oom.fuse_pos _ _ _ _ _ _ q1820 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1818
                                                             have q1822 := Oom.fuse_left _ _ _ _ _ _ q170 q212 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1823 := Oom.fuse_cancel _ _ _ _ _ _ q1822 q183 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1824 := Oom.fuse_both _ _ _ _ _ _ q1823 Oom.dotU (Int.ofNat 0) (Int.ofNat 82) (Int.negSucc 81) (@Eq.refl ℤ (Int.negSucc 81))
                                                             have q1825 := Oom.fuse_neg _ _ _ _ _ _ q1824 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1821
                                                             have q1826 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q183 (Oom.dot (Int.ofNat 1) q212 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q7 _
                                                               (@Oom.eq_le q7 _ rfl)) q1825
                                                             have q1827 := Oom.fuse_left _ _ _ _ _ _ q179 (Oom.L (2 ^ shield 1000)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1828 := Oom.fuse_cancel _ _ _ _ _ _ q1827 q183 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1829 := Oom.fuse_both _ _ _ _ _ _ q1828 Oom.dotU (Int.negSucc 1081) (Int.ofNat 82) (Int.negSucc 999) (@Eq.refl ℤ (Int.negSucc 999))
                                                             have q1830 := Oom.fuse_pos _ _ _ _ _ _ q1829 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q203 (Oom.FM.Forward.toHolds _ _ q1826)
                                                             have q1831 := Oom.fuse_neg _ _ _ _ _ _ q190 rfl rfl rfl false false q1830
                                                             have q1832 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000040008) (Int.ofNat 3)
                                                             have q1833 := Oom.fuse_both _ _ _ _ _ _ q1832 q20 (Int.ofNat 4) (Int.negSucc 999999999999999999)
                                                               (Int.negSucc 333333333333333333666666666666666663333333333333346669333333333333333331) q1787
                                                             have q1834 := Oom.fuse_cancel _ _ _ _ _ _ q1833 q22 (Int.negSucc 1000000000000000000999999999999999990000000000000040007) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1835 := Oom.fuse_both _ _ _ _ _ _ q1834 Oom.dotU (Int.negSucc 1082) (Int.ofNat 0) (Int.negSucc 360) (@Eq.refl ℤ (Int.negSucc 1082))
                                                             have q1836 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 333333333333333333666666666666666663333333333333346669333333333333333332) (Int.ofNat 1)
                                                             have q1837 := @Eq.refl ℤ (Int.negSucc 333333333333333333666666666666666663333333333333346669333333333333333331999999999999999999)
                                                             have q1838 := Oom.fuse_right _ _ _ _ _ _ q1836 (Oom.V c.dS) (Int.negSucc 999999999999999999)
                                                               (Int.negSucc 333333333333333333666666666666666663333333333333346669333333333333333331999999999999999999) q1837
                                                             have q1839 := Oom.fuse_cancel _ _ _ _ _ _ q1838 q20 (Int.negSucc 333333333333333333666666666666666663333333333333346669333333333333333331) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1840 := Oom.fuse_both _ _ _ _ _ _ q1839 Oom.dotU (Int.negSucc 360) (Int.ofNat 0) (Int.negSucc 360) (@Eq.refl ℤ (Int.negSucc 360))
                                                             have q1841 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 333333333333333333666666666666666663333333333333346669333333333333333332000000000000000000) (Int.ofNat 1)
                                                             have q1842 := @Eq.refl ℤ (Int.negSucc 333333333333333333666666666666666663333333333333346669333333333333333331999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             have q1843 := Oom.fuse_right _ _ _ _ _ _ q1841 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 333333333333333333666666666666666663333333333333346669333333333333333331999999999999999999999999999999999999999999999999999999999999999999999999) q1842
                                                             have q1844 := Oom.fuse_cancel _ _ _ _ _ _ q1843 (Oom.V c.dS) (Int.negSucc 333333333333333333666666666666666663333333333333346669333333333333333331999999999999999999) (Int.ofNat 1)
                                                               (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1845 := Oom.fuse_both _ _ _ _ _ _ q1844 Oom.dotU (Int.negSucc 360) (Int.ofNat 0) (Int.negSucc 360) (@Eq.refl ℤ (Int.negSucc 360))
                                                             have q1846 := Oom.fuse_nil (Int.ofNat 1)
                                                               (Int.ofNat 333333333333333333666666666666666663333333333333346669333333333333333332000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 333333333333333333666666666666666663333333333333346669333333333333333332000000000000000000000000000000000000000000000000000000000000000000000000000000000000000361)
                                                             have q1847 := Oom.fuse_cancel _ _ _ _ _ _ q1846 (Oom.V c.M)
                                                               (Int.negSucc 333333333333333333666666666666666663333333333333346669333333333333333331999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                               (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1848 := @Eq.refl ℤ (Int.negSucc 333333333333333333666666666666666663333333333333346669333333333333333332000000000000000000000000000000000000000000000000000000000000000000000000000000000000000360)
                                                             have q1849 := Oom.fuse_both _ _ _ _ _ _ q1847 Oom.dotU (Int.negSucc 360) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1848
                                                             have q1850 := Oom.fuse_pos _ _ _ _ _ _ q1849 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q1851 := Oom.fuse_pos _ _ _ _ _ _ q1845 rfl rfl rfl true _ q1850 q134
                                                             have q1852 := Oom.fuse_pos _ _ _ _ _ _ q1840 rfl rfl rfl true _ q1851 q149
                                                             have q1853 := Oom.fuse_pos _ _ _ _ _ _ q1835 rfl rfl rfl true _ q1852 q164
                                                             have q1854 := Oom.fuse_both _ _ _ _ _ _ q1810 Oom.dotU (Int.negSucc 1082) (Int.ofNat 0) (Int.negSucc 1082) rfl
                                                             have q1855 := Oom.fuse_pos _ _ _ _ _ _ q1854 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1853 q343
                                                             have q1856 := Oom.fuse_both _ _ _ _ _ _ q1784 Oom.dotU (Int.negSucc 1082) (Int.ofNat 0) (Int.negSucc 1082) rfl
                                                             have q1857 := Oom.fuse_pos _ _ _ _ _ _ q1856 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1855 q358
                                                             have q1858 := Oom.fuse_both _ _ _ _ _ _ q1780 Oom.dotU (Int.negSucc 1082) (Int.ofNat 0) (Int.negSucc 1082) rfl
                                                             have q1859 := Oom.fuse_pos _ _ _ _ _ _ q1858 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1857 q373
                                                             have q1860 := Oom.fuse_cancel _ _ _ _ _ _ q170 q171 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1861 := Oom.fuse_both _ _ _ _ _ _ q1860 Oom.dotU (Int.negSucc 0) (Int.ofNat 1082) (Int.negSucc 1082) (@Eq.refl ℤ (Int.negSucc 1082))
                                                             have q1862 := Oom.fuse_neg _ _ _ _ _ _ q1861 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1859
                                                             have q1863 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q186 q1831 q1862)
                                                             have q1864 := Oom.fuse_pos _ _ _ _ _ _ q181 rfl rfl rfl true _ Oom.miss_zero q1863
                                                             have q1865 := Oom.fuse_neg _ _ _ _ _ _ q174 rfl rfl rfl false false q1864
                                                             have q1866 := @Eq.refl ℕ (Nat.card I * peak fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))
                                                             have q1867 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q1866))
                                                             have q1869 := Oom.Laws.L_leRow _ _ (peak_le (fun (q1868 : I) => Nat.le_refl (0 + 0)))
                                                             have q1870 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                                             have q1871 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1872 := Oom.fuse_cancel _ _ _ _ _ _ q1871 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1873 := Oom.fuse_both _ _ _ _ _ _ q1872 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q1874 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1875 := Oom.fuse_both _ _ _ _ _ _ q1874 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                             have q1876 := Oom.fuse_pos _ _ _ _ _ _ q1875 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                             have q1877 := Oom.fuse_neg _ _ _ _ _ _ q1873 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1876
                                                             have q1878 := Oom.fuse_both _ _ _ _ _ _ q1874 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1879 := Oom.fuse_pos _ _ _ _ _ _ q1878 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                             have q1880 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q1879
                                                             have q1881 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                               (And.right q1870) q1877 q1880
                                                             have q1882 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1883 := Oom.fuse_both _ _ _ _ _ _ q1882 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                             have q1884 := Oom.fuse_pos _ _ _ _ _ _ q1883 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1881)
                                                             have q1885 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1886 := Oom.fuse_cancel _ _ _ _ _ _ q1885 (Oom.L (peak fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1887 := Oom.fuse_both _ _ _ _ _ _ q1886 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q1888 := Oom.fuse_neg _ _ _ _ _ _ q1887 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1884
                                                             have q1889 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : I) => OfNat.ofNat
                                                               (nat_lit 0) + OfNat.ofNat (nat_lit 0))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ q1869 q1888
                                                             have q1890 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.L (peak fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1891 := Oom.fuse_both _ _ _ _ _ _ q1890 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1892 := Oom.fuse_pos _ _ _ _ _ _ q1891 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                               (Oom.FM.Forward.toHolds _ _ q1889)
                                                             let q1893 := Oom.L (Nat.card I * peak fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))
                                                             let q1894 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1893 Oom.dotZ)
                                                             have q1895 := Oom.FM.Forward.constImp (Oom.Miss false q1894) _ q1892
                                                             have q1896 := Oom.FM.Forward.lift2 (Oom.Miss false q1894) _ _ q1867 (@Oom.FM.Forward.trivialImp _) q1895
                                                             have q1897 := Oom.fuse_cancel _ _ _ _ _ _ q60 q1893 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1898 := Oom.fuse_both _ _ _ _ _ _ q1897 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                             have q1899 := Oom.fuse_pos _ _ _ _ _ _ q1898 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1896)
                                                             have q1900 := Oom.fuse_left _ _ _ _ _ _ q19 q1893 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             let q1901 := @Oom.L (@Finset.sum I ℕ _ (@univ I (Fintype.ofFinite I)) (fun i => 0 + 0))
                                                             have q1902 := Oom.fuse_cancel _ _ _ _ _ _ q1900 q1901 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1903 := Oom.fuse_both _ _ _ _ _ _ q1902 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q1904 := Oom.fuse_neg _ _ _ _ _ _ q1903 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1899
                                                             have q1905 := @Oom.sum_bound I (Fintype.ofFinite I) (fun i => 0 + 0)
                                                             have q1906 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1901 (Oom.dot (Int.ofNat 1) q1893 Oom.dotZ)))) _
                                                               (Oom.Laws.L_leRow _ _ q1905) q1904
                                                             have q1907 := Oom.fuse_cancel _ _ _ _ _ _ q60 q1901 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1908 := Oom.fuse_both _ _ _ _ _ _ q1907 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                             have q1909 := Oom.fuse_pos _ _ _ _ _ _ q1908 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1906)
                                                             have q1910 := Oom.fuse_left _ _ _ _ _ _ q19 q1901 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1911 := Oom.fuse_cancel _ _ _ _ _ _ q1910 (Oom.L (tally fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1912 := Oom.fuse_both _ _ _ _ _ _ q1911 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q1913 := Oom.fuse_neg _ _ _ _ _ _ q1912 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1909
                                                             have q1914 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (tally fun (i : I) => OfNat.ofNat
                                                               (nat_lit 0) + OfNat.ofNat (nat_lit 0))) (Oom.dot (Int.ofNat (nat_lit 1)) q1901 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1913
                                                             have q1915 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.L (tally fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1916 := Oom.fuse_both _ _ _ _ _ _ q1915 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1917 := Oom.fuse_pos _ _ _ _ _ _ q1916 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                               (Oom.FM.Forward.toHolds _ _ q1914)
                                                             have q1918 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 1082) Oom.dotU (Oom.dot (Int.negSucc 0) q30 (Oom.dot (Int.ofNat 1) q28 (Oom.dot (Int.ofNat 1) q26
                                                               (Oom.dot (Int.negSucc 9) q24 (Oom.dot (Int.ofNat 40008) q22 (Oom.dot (Int.negSucc 3) q20 Oom.dotZ)))))))) _ q1917
                                                             have q1919 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q30 (Oom.dot (Int.ofNat 1) q171 Oom.dotZ)))) _ _
                                                               (And.right q166) q1865 q1918
                                                             have q1920 := Oom.fuse_pos _ _ _ _ _ _ q42 rfl rfl rfl true _ q165 (Oom.FM.Forward.toHolds _ _ q1919)
                                                             have q1921 := Oom.fuse_neg _ _ _ _ _ _ q34 rfl rfl rfl false false q1920
                                                             have q1922 := Oom.fuse_cancel _ _ _ _ _ _ q175 q22 (Int.negSucc 90135) (Int.ofNat 90136) rfl
                                                             have q1923 := Oom.fuse_cancel _ _ _ _ _ _ q1922 q24 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                             have q1924 := Oom.fuse_cancel _ _ _ _ _ _ q1923 q26 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1925 := Oom.fuse_cancel _ _ _ _ _ _ q1924 q28 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             let q1926 := Oom.L q16
                                                             have q1927 := Oom.fuse_cancel _ _ _ _ _ _ q1925 q1926 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1928 := Oom.fuse_both _ _ _ _ _ _ q1927 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             let q1930 := peak fun (i : I) => q15
                                                             let q1931 := Oom.L (Nat.card I * q1930)
                                                             let q1932 := Oom.L q1930
                                                             have q1935 := fun (q1929 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1931 (Oom.dot (Int.ofNat 1) q1932 (Oom.dot (Int.ofNat 1) (Oom.L
                                                               (Nat.card I)) Oom.dotZ))))) (q1933 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1931 Oom.dotZ))) => And.left
                                                               (@Oom.Laws.L_mulRow_up _ q1930 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1931 _ _ _ (@Oom.Order.step _ _ _ q1932 _ _ rfl) rfl) q1929) q1933
                                                             have q1936 := Oom.fuse_left _ _ _ _ _ _ q29 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1937 := Oom.fuse_left _ _ _ _ _ _ q1936 q1932 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q1938 := Oom.fuse_cancel _ _ _ _ _ _ q1937 q1931 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1939 := Oom.fuse_both _ _ _ _ _ _ q1938 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1940 := Oom.fuse_both _ _ _ _ _ _ q222 q22 (Int.negSucc 90135) (Int.ofNat 80128) (Int.negSucc 10007) rfl
                                                             have q1941 := Oom.fuse_left _ _ _ _ _ _ q1940 q24 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                             have q1942 := Oom.fuse_left _ _ _ _ _ _ q1941 q26 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1943 := Oom.fuse_left _ _ _ _ _ _ q1942 q28 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1944 := Oom.fuse_left _ _ _ _ _ _ q1943 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1945 := Oom.fuse_cancel _ _ _ _ _ _ q1944 q1932 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1946 := Oom.fuse_both _ _ _ _ _ _ q1945 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q1948 := Oom.Laws.L_leRow _ _ (peak_le (fun (q1947 : I) => Nat.le_refl q15))
                                                             have q1949 := Oom.fuse_right _ _ _ _ _ _ q19 q22 (Int.ofNat 80128) (Int.negSucc 80127) rfl
                                                             let q1950 := Oom.L q15
                                                             have q1951 := Oom.fuse_left _ _ _ _ _ _ q1949 q1950 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1952 := Oom.fuse_cancel _ _ _ _ _ _ q1951 q1932 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1953 := Oom.fuse_both _ _ _ _ _ _ q1952 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1954 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q15))
                                                             have q1955 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q14))
                                                             have q1956 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q13))
                                                             let q1958 := peak fun (i : Fin q10) => OfNat.ofNat (nat_lit 0) + c.h ^ OfNat.ofNat (nat_lit 8)
                                                             let q1959 := Oom.L (Nat.card (Fin q10) * q1958)
                                                             let q1960 := Oom.L q1958
                                                             have q1963 := fun (q1957 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1959 (Oom.dot (Int.ofNat 1) q1960 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card
                                                               (Fin q10))) Oom.dotZ))))) (q1961 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1959 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q1958 _ rfl)
                                                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1959 _ _ _ (@Oom.Order.step _ _ _ q1960 _ _ rfl) rfl) q1957) q1961
                                                             have q1964 := Oom.fuse_left _ _ _ _ _ _ q1949 (Oom.L (Nat.card (Fin q10))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1965 := Oom.fuse_left _ _ _ _ _ _ q1964 q1960 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1966 := Oom.fuse_cancel _ _ _ _ _ _ q1965 q1959 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1967 := Oom.fuse_both _ _ _ _ _ _ q1966 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1968 := Oom.fuse_both _ _ _ _ _ _ q60 q22 (Int.negSucc 80127) (Int.ofNat 80000) (Int.negSucc 127) rfl
                                                             have q1969 := Oom.fuse_left _ _ _ _ _ _ q1968 (Oom.L (Nat.card (Fin q10))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1970 := Oom.fuse_cancel _ _ _ _ _ _ q1969 q1960 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q1971 := Oom.fuse_both _ _ _ _ _ _ q1970 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1972 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q10))
                                                             have q1973 := Oom.fuse_right _ _ _ _ _ _ q19 q22 (Int.ofNat 128) (Int.negSucc 127) rfl
                                                             have q1974 := Oom.fuse_left _ _ _ _ _ _ q1973 (Oom.L q10) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q1975 := Oom.fuse_cancel _ _ _ _ _ _ q1974 (Oom.L (Nat.card (Fin q10))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1976 := Oom.fuse_both _ _ _ _ _ _ q1975 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1977 := Oom.Laws.L_leRow _ _ (Oom.eq_le q10 _ (@Eq.refl ℕ (c.p ^ shield 128)))
                                                             have q1978 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 128)) _ (shield_eq 128) (@Eq.refl Bool true)
                                                             have q1979 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 128)
                                                             have q1980 := Oom.fuse_right _ _ _ _ _ _ q1979 q22 (Int.ofNat 128) (Int.negSucc 0) rfl
                                                             have q1981 := Oom.fuse_left _ _ _ _ _ _ q1980 q597 (Int.ofNat 128) (Int.ofNat 1) rfl
                                                             let q1982 := Oom.L (c.p ^ shield 128)
                                                             have q1983 := Oom.fuse_cancel _ _ _ _ _ _ q1981 q1982 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q1984 := Oom.fuse_both _ _ _ _ _ _ q1983 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q1985 := Oom.fuse_neg _ _ _ _ _ _ q1984 rfl rfl rfl false false q616
                                                             have q1986 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128) (Int.ofNat 1)
                                                             have q1987 := Oom.fuse_right _ _ _ _ _ _ q1986 q20 (Int.negSucc 999999999999999999) (Int.negSucc 127999999999999999999) rfl
                                                             have q1988 := Oom.fuse_cancel _ _ _ _ _ _ q1987 q22 (Int.negSucc 127) (Int.ofNat 1) rfl
                                                             have q1989 := Oom.fuse_both _ _ _ _ _ _ q1988 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1990 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128000000000000000000) (Int.ofNat 1)
                                                             have q1991 := Oom.fuse_right _ _ _ _ _ _ q1990 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 127999999999999999999999999999999999999) rfl
                                                             have q1992 := Oom.fuse_cancel _ _ _ _ _ _ q1991 q20 (Int.negSucc 127999999999999999999) (Int.ofNat 1) rfl
                                                             have q1993 := Oom.fuse_both _ _ _ _ _ _ q1992 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1994 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128000000000000000000000000000000000000) (Int.ofNat 1)
                                                             have q1995 := Oom.fuse_right _ _ _ _ _ _ q1994 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 127999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                             have q1996 := Oom.fuse_cancel _ _ _ _ _ _ q1995 (Oom.V c.dS) (Int.negSucc 127999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q1997 := Oom.fuse_both _ _ _ _ _ _ q1996 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q1998 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q1999 := Oom.fuse_cancel _ _ _ _ _ _ q1998 (Oom.V c.M) (Int.negSucc 127999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                               (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2000 := @Eq.refl ℤ (Int.negSucc 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             have q2001 := Oom.fuse_both _ _ _ _ _ _ q1999 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2000
                                                             have q2002 := Oom.fuse_pos _ _ _ _ _ _ q2001 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q2003 := Oom.fuse_pos _ _ _ _ _ _ q1997 rfl rfl rfl true _ q2002 q134
                                                             have q2004 := Oom.fuse_pos _ _ _ _ _ _ q1993 rfl rfl rfl true _ q2003 q149
                                                             have q2005 := Oom.fuse_pos _ _ _ _ _ _ q1989 rfl rfl rfl true _ q2004 q164
                                                             have q2006 := Oom.fuse_cancel _ _ _ _ _ _ q1973 q1982 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2007 := Oom.fuse_both _ _ _ _ _ _ q2006 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q2008 := Oom.fuse_neg _ _ _ _ _ _ q2007 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2005
                                                             have q2009 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1982 (Oom.dot (Int.ofNat 128) q597 Oom.dotZ)))) (Oom.Miss false
                                                               (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1982 Oom.dotZ))) _ q1978 q1985 q2008
                                                             have q2010 := Oom.fuse_cancel _ _ _ _ _ _ q60 q22 (Int.negSucc 127) (Int.ofNat 128) rfl
                                                             have q2011 := Oom.fuse_cancel _ _ _ _ _ _ q2010 q1982 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2012 := Oom.fuse_both _ _ _ _ _ _ q2011 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2013 := Oom.fuse_pos _ _ _ _ _ _ q2012 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2009)
                                                             have q2014 := Oom.fuse_left _ _ _ _ _ _ q1973 q1982 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2015 := Oom.fuse_cancel _ _ _ _ _ _ q2014 (Oom.L q10) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2016 := Oom.fuse_both _ _ _ _ _ _ q2015 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2017 := Oom.fuse_neg _ _ _ _ _ _ q2016 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2013
                                                             have q2018 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q10) (Oom.dot (Int.ofNat 1) q1982 Oom.dotZ)))) _ q1977 q2017
                                                             have q2019 := Oom.fuse_cancel _ _ _ _ _ _ q2010 (Oom.L q10) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2020 := Oom.fuse_both _ _ _ _ _ _ q2019 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2021 := Oom.fuse_pos _ _ _ _ _ _ q2020 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2018)
                                                             have q2022 := Oom.fuse_neg _ _ _ _ _ _ q1976 rfl rfl rfl false false q2021
                                                             have q2023 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin q10))) (Oom.dot (Int.ofNat 1)
                                                               (Oom.L q10) Oom.dotZ)))) _ q1972 q2022
                                                             have q2024 := Oom.fuse_cancel _ _ _ _ _ _ q2010 (Oom.L (Nat.card (Fin q10))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2025 := Oom.fuse_both _ _ _ _ _ _ q2024 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2026 := Oom.fuse_pos _ _ _ _ _ _ q2025 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2023)
                                                             have q2028 := fun (q2027 : Fin q10) => Nat.le_refl (0 + c.h ^ 8)
                                                             have q2029 := Oom.fuse_right _ _ _ _ _ _ q19 q22 (Int.ofNat 80000) (Int.negSucc 79999) rfl
                                                             let q2030 := Oom.L (0 + c.h ^ 8)
                                                             have q2031 := Oom.fuse_left _ _ _ _ _ _ q2029 q2030 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2032 := Oom.fuse_cancel _ _ _ _ _ _ q2031 q1960 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2033 := Oom.fuse_both _ _ _ _ _ _ q2032 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2034 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + c.h ^ 8))
                                                             have q2035 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.h ^ 8)) _ (@Eq.refl ℕ 8) (@Eq.refl Bool true)
                                                             have q2036 := Oom.fuse_right _ _ _ _ _ _ q899 q22 (Int.ofNat 80000) (Int.negSucc 9999) rfl
                                                             have q2037 := Oom.fuse_left _ _ _ _ _ _ q2036 q573 (Int.ofNat 8) (Int.ofNat 1) rfl
                                                             let q2038 := Oom.L (c.h ^ 8)
                                                             have q2039 := Oom.fuse_cancel _ _ _ _ _ _ q2037 q2038 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2040 := Oom.fuse_both _ _ _ _ _ _ q2039 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2041 := Oom.fuse_neg _ _ _ _ _ _ q2040 rfl rfl rfl false false q1172
                                                             have q2042 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 80000) (Int.ofNat 1)
                                                             have q2043 := Oom.fuse_right _ _ _ _ _ _ q2042 q20 (Int.negSucc 999999999999999999) (Int.negSucc 79999999999999999999999) rfl
                                                             have q2044 := Oom.fuse_cancel _ _ _ _ _ _ q2043 q22 (Int.negSucc 79999) (Int.ofNat 1) rfl
                                                             have q2045 := Oom.fuse_both _ _ _ _ _ _ q2044 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2046 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 80000000000000000000000) (Int.ofNat 1)
                                                             have q2047 := Oom.fuse_right _ _ _ _ _ _ q2046 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 79999999999999999999999999999999999999999) rfl
                                                             have q2048 := Oom.fuse_cancel _ _ _ _ _ _ q2047 q20 (Int.negSucc 79999999999999999999999) (Int.ofNat 1) rfl
                                                             have q2049 := Oom.fuse_both _ _ _ _ _ _ q2048 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2050 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 80000000000000000000000000000000000000000) (Int.ofNat 1)
                                                             have q2051 := Oom.fuse_right _ _ _ _ _ _ q2050 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 79999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                             have q2052 := Oom.fuse_cancel _ _ _ _ _ _ q2051 (Oom.V c.dS) (Int.negSucc 79999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2053 := Oom.fuse_both _ _ _ _ _ _ q2052 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2054 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q2055 := Oom.fuse_cancel _ _ _ _ _ _ q2054 (Oom.V c.M) (Int.negSucc 79999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                               (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2056 := @Eq.refl ℤ (Int.negSucc 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             have q2057 := Oom.fuse_both _ _ _ _ _ _ q2055 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2056
                                                             have q2058 := Oom.fuse_pos _ _ _ _ _ _ q2057 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q2059 := Oom.fuse_pos _ _ _ _ _ _ q2053 rfl rfl rfl true _ q2058 q134
                                                             have q2060 := Oom.fuse_pos _ _ _ _ _ _ q2049 rfl rfl rfl true _ q2059 q149
                                                             have q2061 := Oom.fuse_pos _ _ _ _ _ _ q2045 rfl rfl rfl true _ q2060 q164
                                                             have q2062 := Oom.fuse_cancel _ _ _ _ _ _ q2029 q2038 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2063 := Oom.fuse_both _ _ _ _ _ _ q2062 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q2064 := Oom.fuse_neg _ _ _ _ _ _ q2063 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2061
                                                             have q2065 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2038 (Oom.dot (Int.ofNat 8) q573 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                               (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2038 Oom.dotZ))) _ q2035 q2041 q2064
                                                             have q2066 := Oom.fuse_cancel _ _ _ _ _ _ q60 q22 (Int.negSucc 79999) (Int.ofNat 80000) rfl
                                                             have q2067 := Oom.fuse_cancel _ _ _ _ _ _ q2066 q2038 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2068 := Oom.fuse_both _ _ _ _ _ _ q2067 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2069 := Oom.fuse_pos _ _ _ _ _ _ q2068 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2065)
                                                             have q2070 := Oom.fuse_left _ _ _ _ _ _ q2029 q2038 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2071 := Oom.fuse_cancel _ _ _ _ _ _ q2070 q2030 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2072 := Oom.fuse_both _ _ _ _ _ _ q2071 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2073 := Oom.fuse_neg _ _ _ _ _ _ q2072 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2069
                                                             have q2074 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2030 (Oom.dot (Int.ofNat 1) q2038 Oom.dotZ)))) _ _ (And.right
                                                               (And.right q2034)) q2073 (@Oom.FM.Forward.constImp _ _ q1879)
                                                             have q2075 := Oom.fuse_cancel _ _ _ _ _ _ q2066 q2030 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2076 := Oom.fuse_both _ _ _ _ _ _ q2075 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2077 := Oom.fuse_pos _ _ _ _ _ _ q2076 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2074)
                                                             have q2078 := Oom.fuse_neg _ _ _ _ _ _ q2033 rfl rfl rfl false false q2077
                                                             have q2079 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1960 (Oom.dot (Int.ofNat 1) q2030 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                               (peak_le q2028)) q2078
                                                             have q2080 := Oom.fuse_pos _ _ _ _ _ _ q1971 rfl rfl rfl true _ q2026 (Oom.FM.Forward.toHolds _ _ q2079)
                                                             have q2081 := Oom.fuse_neg _ _ _ _ _ _ q1967 rfl rfl rfl false false q2080
                                                             have q2082 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 80128) (Int.ofNat 1)
                                                             have q2083 := Oom.fuse_right _ _ _ _ _ _ q2082 q20 (Int.negSucc 999999999999999999) (Int.negSucc 80127999999999999999999) rfl
                                                             have q2084 := Oom.fuse_cancel _ _ _ _ _ _ q2083 q22 (Int.negSucc 80127) (Int.ofNat 1) rfl
                                                             have q2085 := Oom.fuse_both _ _ _ _ _ _ q2084 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2086 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 80128000000000000000000) (Int.ofNat 1)
                                                             have q2087 := Oom.fuse_right _ _ _ _ _ _ q2086 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 80127999999999999999999999999999999999999) rfl
                                                             have q2088 := Oom.fuse_cancel _ _ _ _ _ _ q2087 q20 (Int.negSucc 80127999999999999999999) (Int.ofNat 1) rfl
                                                             have q2089 := Oom.fuse_both _ _ _ _ _ _ q2088 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2090 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 80128000000000000000000000000000000000000) (Int.ofNat 1)
                                                             have q2091 := Oom.fuse_right _ _ _ _ _ _ q2090 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 80127999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                             have q2092 := Oom.fuse_cancel _ _ _ _ _ _ q2091 (Oom.V c.dS) (Int.negSucc 80127999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2093 := Oom.fuse_both _ _ _ _ _ _ q2092 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2094 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 80128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 80128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q2095 := Oom.fuse_cancel _ _ _ _ _ _ q2094 (Oom.V c.M) (Int.negSucc 80127999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                               (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2096 := @Eq.refl ℤ (Int.negSucc 80128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             have q2097 := Oom.fuse_both _ _ _ _ _ _ q2095 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2096
                                                             have q2098 := Oom.fuse_pos _ _ _ _ _ _ q2097 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q2099 := Oom.fuse_pos _ _ _ _ _ _ q2093 rfl rfl rfl true _ q2098 q134
                                                             have q2100 := Oom.fuse_pos _ _ _ _ _ _ q2089 rfl rfl rfl true _ q2099 q149
                                                             have q2101 := Oom.fuse_pos _ _ _ _ _ _ q2085 rfl rfl rfl true _ q2100 q164
                                                             have q2102 := Oom.fuse_cancel _ _ _ _ _ _ q1949 q1959 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2103 := Oom.fuse_both _ _ _ _ _ _ q2102 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q2104 := Oom.fuse_neg _ _ _ _ _ _ q2103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2101
                                                             have q2105 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1963 q2081 q2104)
                                                             have q2106 := Oom.fuse_cancel _ _ _ _ _ _ q60 q22 (Int.negSucc 80127) (Int.ofNat 80128) rfl
                                                             have q2107 := Oom.fuse_cancel _ _ _ _ _ _ q2106 q1959 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2108 := Oom.fuse_both _ _ _ _ _ _ q2107 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2109 := Oom.fuse_pos _ _ _ _ _ _ q2108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2105
                                                             have q2110 := Oom.fuse_left _ _ _ _ _ _ q1949 q1959 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             let q2111 := @Oom.L (@Finset.sum (Fin q10) ℕ _ (@univ (Fin q10) (Fintype.ofFinite (Fin q10))) (fun i => 0 + c.h ^ 8))
                                                             have q2112 := Oom.fuse_cancel _ _ _ _ _ _ q2110 q2111 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2113 := Oom.fuse_both _ _ _ _ _ _ q2112 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2114 := Oom.fuse_neg _ _ _ _ _ _ q2113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2109
                                                             have q2115 := @Oom.sum_bound (Fin q10) (Fintype.ofFinite (Fin q10)) (fun i => 0 + c.h ^ 8)
                                                             have q2116 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2111 (Oom.dot (Int.ofNat 1) q1959 Oom.dotZ)))) _
                                                               (Oom.Laws.L_leRow _ _ q2115) q2114
                                                             have q2117 := Oom.fuse_cancel _ _ _ _ _ _ q2106 q2111 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2118 := Oom.fuse_both _ _ _ _ _ _ q2117 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2119 := Oom.fuse_pos _ _ _ _ _ _ q2118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2116)
                                                             have q2120 := Oom.fuse_left _ _ _ _ _ _ q1949 q2111 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             let q2121 := Oom.L q12
                                                             have q2122 := Oom.fuse_cancel _ _ _ _ _ _ q2120 q2121 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2123 := Oom.fuse_both _ _ _ _ _ _ q2122 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2124 := Oom.fuse_neg _ _ _ _ _ _ q2123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2119
                                                             have q2125 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2121 (Oom.dot (Int.ofNat 1) q2111 Oom.dotZ)))) _
                                                               (@Oom.Laws.L_leRow q12 _ (@Oom.eq_le q12 _ rfl)) q2124
                                                             have q2126 := Oom.fuse_cancel _ _ _ _ _ _ q2106 q2121 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2127 := Oom.fuse_both _ _ _ _ _ _ q2126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2128 := Oom.fuse_pos _ _ _ _ _ _ q2127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2125)
                                                             have q2129 := Oom.fuse_left _ _ _ _ _ _ q1949 q2121 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             let q2130 := Oom.L q13
                                                             have q2131 := Oom.fuse_cancel _ _ _ _ _ _ q2129 q2130 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2132 := Oom.fuse_both _ _ _ _ _ _ q2131 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2133 := Oom.fuse_neg _ _ _ _ _ _ q2132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2128
                                                             have q2134 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2130 (Oom.dot (Int.ofNat 1) q2121 Oom.dotZ)))) _ _
                                                               (And.right q1956) q2133 (@Oom.FM.Forward.constImp _ _ q1879)
                                                             have q2135 := Oom.fuse_cancel _ _ _ _ _ _ q2106 q2130 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2136 := Oom.fuse_both _ _ _ _ _ _ q2135 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2137 := Oom.fuse_pos _ _ _ _ _ _ q2136 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2134)
                                                             have q2138 := Oom.fuse_left _ _ _ _ _ _ q1949 q2130 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             let q2139 := Oom.L q14
                                                             have q2140 := Oom.fuse_cancel _ _ _ _ _ _ q2138 q2139 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2141 := Oom.fuse_both _ _ _ _ _ _ q2140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2142 := Oom.fuse_neg _ _ _ _ _ _ q2141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2137
                                                             have q2143 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2139 (Oom.dot (Int.ofNat 1) q2130 Oom.dotZ)))) _ _
                                                               (And.right q1955) q2142 (@Oom.FM.Forward.constImp _ _ q1879)
                                                             have q2144 := Oom.fuse_cancel _ _ _ _ _ _ q2106 q2139 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2145 := Oom.fuse_both _ _ _ _ _ _ q2144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2146 := Oom.fuse_pos _ _ _ _ _ _ q2145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2143)
                                                             have q2147 := Oom.fuse_left _ _ _ _ _ _ q1949 q2139 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2148 := Oom.fuse_cancel _ _ _ _ _ _ q2147 q1950 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2149 := Oom.fuse_both _ _ _ _ _ _ q2148 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2150 := Oom.fuse_neg _ _ _ _ _ _ q2149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2146
                                                             have q2151 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1950 (Oom.dot (Int.ofNat 1) q2139 Oom.dotZ)))) _ _
                                                               (And.left q1954) q2150 (@Oom.FM.Forward.constImp _ _ q1879)
                                                             have q2152 := Oom.fuse_cancel _ _ _ _ _ _ q2106 q1950 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2153 := Oom.fuse_both _ _ _ _ _ _ q2152 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2154 := Oom.fuse_pos _ _ _ _ _ _ q2153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2151)
                                                             have q2155 := Oom.fuse_neg _ _ _ _ _ _ q1953 rfl rfl rfl false false q2154
                                                             have q2156 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1932 (Oom.dot (Int.ofNat 1) q1950 Oom.dotZ)))) _ q1948 q2155
                                                             have q2157 := Oom.fuse_pos _ _ _ _ _ _ q1946 rfl rfl rfl true _ q943 (Oom.FM.Forward.toHolds _ _ q2156)
                                                             have q2158 := Oom.fuse_neg _ _ _ _ _ _ q1939 rfl rfl rfl false false q2157
                                                             have q2159 := Oom.fuse_left _ _ _ _ _ _ q222 q22 (Int.negSucc 90135) (Int.negSucc 90135) rfl
                                                             have q2160 := Oom.fuse_left _ _ _ _ _ _ q2159 q24 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                             have q2161 := Oom.fuse_both _ _ _ _ _ _ q2160 q26 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                                                             have q2162 := Oom.fuse_cancel _ _ _ _ _ _ q2161 q28 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2163 := Oom.fuse_both _ _ _ _ _ _ q2162 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q2164 := Oom.fuse_left _ _ _ _ _ _ q297 q22 (Int.negSucc 90135) (Int.negSucc 90135) rfl
                                                             have q2165 := Oom.fuse_both _ _ _ _ _ _ q2164 q24 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                                                             have q2166 := Oom.fuse_cancel _ _ _ _ _ _ q2165 q26 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2167 := Oom.fuse_both _ _ _ _ _ _ q2166 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2168 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000090136) (Int.ofNat 1)
                                                             have q2169 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000090135999999999999999995)
                                                             have q2170 := Oom.fuse_both _ _ _ _ _ _ q2168 q20 (Int.ofNat 4) (Int.negSucc 999999999999999999)
                                                               (Int.negSucc 1000000000000000000999999999999999990000000000000090135999999999999999995) q2169
                                                             have q2171 := Oom.fuse_cancel _ _ _ _ _ _ q2170 q22 (Int.negSucc 1000000000000000000999999999999999990000000000000090135) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2172 := Oom.fuse_both _ _ _ _ _ _ q2171 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2173 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000090135999999999999999996) (Int.ofNat 1)
                                                             have q2174 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000090135999999999999999995999999999999999999)
                                                             have q2175 := Oom.fuse_right _ _ _ _ _ _ q2173 (Oom.V c.dS) (Int.negSucc 999999999999999999)
                                                               (Int.negSucc 1000000000000000000999999999999999990000000000000090135999999999999999995999999999999999999) q2174
                                                             have q2176 := Oom.fuse_cancel _ _ _ _ _ _ q2175 q20 (Int.negSucc 1000000000000000000999999999999999990000000000000090135999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ
                                                               (Int.ofNat 0))
                                                             have q2177 := Oom.fuse_both _ _ _ _ _ _ q2176 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2178 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000090135999999999999999996000000000000000000) (Int.ofNat 1)
                                                             have q2179 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000090135999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             have q2180 := Oom.fuse_right _ _ _ _ _ _ q2178 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 1000000000000000000999999999999999990000000000000090135999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q2179
                                                             have q2181 := Oom.fuse_cancel _ _ _ _ _ _ q2180 (Oom.V c.dS) (Int.negSucc 1000000000000000000999999999999999990000000000000090135999999999999999995999999999999999999)
                                                               (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2182 := Oom.fuse_both _ _ _ _ _ _ q2181 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2183 := Oom.fuse_nil (Int.ofNat 1)
                                                               (Int.ofNat 1000000000000000000999999999999999990000000000000090135999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 1000000000000000000999999999999999990000000000000090135999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q2184 := Oom.fuse_cancel _ _ _ _ _ _ q2183 (Oom.V c.M)
                                                               (Int.negSucc 1000000000000000000999999999999999990000000000000090135999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                               (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2185 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000090135999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             have q2186 := Oom.fuse_both _ _ _ _ _ _ q2184 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2185
                                                             have q2187 := Oom.fuse_pos _ _ _ _ _ _ q2186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q2188 := Oom.fuse_pos _ _ _ _ _ _ q2182 rfl rfl rfl true _ q2187 q134
                                                             have q2189 := Oom.fuse_pos _ _ _ _ _ _ q2177 rfl rfl rfl true _ q2188 q149
                                                             have q2190 := Oom.fuse_pos _ _ _ _ _ _ q2172 rfl rfl rfl true _ q2189 q164
                                                             have q2191 := Oom.fuse_both _ _ _ _ _ _ q303 q22 (Int.negSucc 90135) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000090135) rfl
                                                             have q2192 := Oom.fuse_cancel _ _ _ _ _ _ q2191 q24 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2193 := Oom.fuse_both _ _ _ _ _ _ q2192 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2194 := Oom.fuse_pos _ _ _ _ _ _ q2193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2190 q343
                                                             have q2195 := Oom.fuse_pos _ _ _ _ _ _ q2167 rfl rfl rfl true _ q2194 q358
                                                             have q2196 := Oom.fuse_pos _ _ _ _ _ _ q2163 rfl rfl rfl true _ q2195 q373
                                                             have q2197 := Oom.fuse_cancel _ _ _ _ _ _ q29 q1931 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2198 := Oom.fuse_both _ _ _ _ _ _ q2197 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2199 := Oom.fuse_neg _ _ _ _ _ _ q2198 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2196
                                                             have q2200 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1935 q2158 q2199)
                                                             have q2201 := Oom.fuse_cancel _ _ _ _ _ _ q1925 q1931 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2202 := Oom.fuse_both _ _ _ _ _ _ q2201 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2203 := Oom.fuse_pos _ _ _ _ _ _ q2202 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2200
                                                             let q2204 := @Oom.L (@Finset.sum I ℕ _ (@univ I (Fintype.ofFinite I)) (fun i => q15))
                                                             have q2205 := Oom.fuse_left _ _ _ _ _ _ q29 q1931 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2206 := Oom.fuse_cancel _ _ _ _ _ _ q2205 q2204 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2207 := Oom.fuse_both _ _ _ _ _ _ q2206 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2208 := Oom.fuse_neg _ _ _ _ _ _ q2207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2203
                                                             have q2209 := @Oom.sum_bound I (Fintype.ofFinite I) (fun i => q15)
                                                             have q2210 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2204 (Oom.dot (Int.ofNat 1) q1931 Oom.dotZ)))) _
                                                               (Oom.Laws.L_leRow _ _ q2209) q2208
                                                             have q2211 := Oom.fuse_cancel _ _ _ _ _ _ q1925 q2204 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2212 := Oom.fuse_both _ _ _ _ _ _ q2211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2213 := Oom.fuse_pos _ _ _ _ _ _ q2212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2210)
                                                             have q2214 := Oom.fuse_left _ _ _ _ _ _ q29 q2204 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2215 := Oom.fuse_cancel _ _ _ _ _ _ q2214 q1926 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2216 := Oom.fuse_both _ _ _ _ _ _ q2215 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2217 := Oom.fuse_neg _ _ _ _ _ _ q2216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2213
                                                             have q2218 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1926 (Oom.dot (Int.ofNat 1) q2204 Oom.dotZ)))) _
                                                               (@Oom.Laws.L_leRow q16 _ (@Oom.eq_le q16 _ rfl)) q2217
                                                             have q2219 := Oom.fuse_pos _ _ _ _ _ _ q1928 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2218)
                                                             have q2220 := Oom.fuse_left _ _ _ _ _ _ q29 q1926 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2221 := Oom.fuse_cancel _ _ _ _ _ _ q2220 q32 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2222 := Oom.fuse_both _ _ _ _ _ _ q2221 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2223 := Oom.fuse_neg _ _ _ _ _ _ q2222 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2219
                                                             have q2224 := Oom.fuse_cancel _ _ _ _ _ _ q60 q20 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                             have q2225 := Oom.fuse_both _ _ _ _ _ _ q2224 q22 (Int.ofNat 90136) (Int.negSucc 209999) (Int.negSucc 119863) rfl
                                                             have q2226 := Oom.fuse_cancel _ _ _ _ _ _ q2225 q24 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                             have q2227 := Oom.fuse_cancel _ _ _ _ _ _ q2226 q26 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2228 := Oom.fuse_cancel _ _ _ _ _ _ q2227 q28 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2229 := Oom.fuse_cancel _ _ _ _ _ _ q2228 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2230 := Oom.fuse_both _ _ _ _ _ _ q2229 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                             have q2231 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 119864) (Int.ofNat 1)
                                                             have q2232 := Oom.fuse_right _ _ _ _ _ _ q2231 q20 (Int.negSucc 999999999999999999) (Int.negSucc 119863999999999999999999) rfl
                                                             have q2233 := Oom.fuse_cancel _ _ _ _ _ _ q2232 q22 (Int.negSucc 119863) (Int.ofNat 1) rfl
                                                             have q2234 := Oom.fuse_both _ _ _ _ _ _ q2233 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q2235 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 119864000000000000000000) (Int.ofNat 1)
                                                             have q2236 := Oom.fuse_right _ _ _ _ _ _ q2235 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 119863999999999999999999999999999999999999) rfl
                                                             have q2237 := Oom.fuse_cancel _ _ _ _ _ _ q2236 q20 (Int.negSucc 119863999999999999999999) (Int.ofNat 1) rfl
                                                             have q2238 := Oom.fuse_both _ _ _ _ _ _ q2237 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q2239 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 119864000000000000000000000000000000000000) (Int.ofNat 1)
                                                             have q2240 := Oom.fuse_right _ _ _ _ _ _ q2239 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 119863999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                             have q2241 := Oom.fuse_cancel _ _ _ _ _ _ q2240 (Oom.V c.dS) (Int.negSucc 119863999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2242 := Oom.fuse_both _ _ _ _ _ _ q2241 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q2243 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 119864000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 119863999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             have q2244 := Oom.fuse_cancel _ _ _ _ _ _ q2243 (Oom.V c.M) (Int.negSucc 119863999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                               (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2245 := @Eq.refl ℤ (Int.negSucc 119863999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998)
                                                             have q2246 := Oom.fuse_both _ _ _ _ _ _ q2244 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2245
                                                             have q2247 := Oom.fuse_pos _ _ _ _ _ _ q2246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q2248 := Oom.fuse_pos _ _ _ _ _ _ q2242 rfl rfl rfl true _ q2247 q134
                                                             have q2249 := Oom.fuse_pos _ _ _ _ _ _ q2238 rfl rfl rfl true _ q2248 q149
                                                             have q2250 := Oom.fuse_pos _ _ _ _ _ _ q2234 rfl rfl rfl true _ q2249 q164
                                                             let q2252 := Oom.L (toll c (shield 200000))
                                                             have q2255 := Oom.fuse_right _ _ _ _ _ _ q19 q20 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                             have q2256 := Oom.fuse_right _ _ _ _ _ _ q2255 q22 (Int.negSucc 209999) (Int.ofNat 210000) rfl
                                                             have q2257 := Oom.fuse_right _ _ _ _ _ _ q2256 q24 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                             have q2258 := Oom.fuse_right _ _ _ _ _ _ q2257 q26 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q2259 := Oom.fuse_right _ _ _ _ _ _ q2258 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2260 := Oom.fuse_left _ _ _ _ _ _ q2259 q2252 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2261 := Oom.fuse_cancel _ _ _ _ _ _ q2260 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2262 := Oom.fuse_both _ _ _ _ _ _ q2261 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2263 := Oom.fuse_cancel _ _ _ _ _ _ q2224 q22 (Int.ofNat 210000) (Int.negSucc 209999) rfl
                                                             have q2264 := Oom.fuse_cancel _ _ _ _ _ _ q2263 q24 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                             have q2265 := Oom.fuse_cancel _ _ _ _ _ _ q2264 q26 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2266 := Oom.fuse_cancel _ _ _ _ _ _ q2265 q28 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2267 := Oom.fuse_cancel _ _ _ _ _ _ q2266 q2252 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2268 := Oom.fuse_both _ _ _ _ _ _ q2267 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             let q2270 := 2 ^ (shield 200000 * c.dp)
                                                             let q2271 := Oom.L (q450 * q2270)
                                                             have q2273 := fun (q2269 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2252 (Oom.dot (Int.negSucc 0) q2271 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                               (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q2271 q2252 _ _ rfl) q2269)
                                                             let q2275 := Oom.L q2270
                                                             have q2279 := fun (q2274 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2271 (Oom.dot (Int.negSucc 0) q2275 q480)))) (q2276 : Oom.Miss false q481)
                                                               (q2277 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2275 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                               (@Oom.Order.ins _ q2271 _ _ _ (@Oom.Order.step _ _ q455 q2275 _ q480 rfl) rfl) q2274) q2276 q2277
                                                             have q2280 := Oom.fuse_left _ _ _ _ _ _ q2259 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2281 := Oom.fuse_left _ _ _ _ _ _ q2280 q2275 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2282 := Oom.fuse_cancel _ _ _ _ _ _ q2281 q2271 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2283 := Oom.fuse_both _ _ _ _ _ _ q2282 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2284 := Oom.fuse_left _ _ _ _ _ _ q60 q20 (Int.negSucc 3) (Int.negSucc 3) rfl
                                                             have q2285 := Oom.fuse_both _ _ _ _ _ _ q2284 q22 (Int.ofNat 210000) (Int.negSucc 199999) (Int.ofNat 10000) rfl
                                                             have q2286 := Oom.fuse_left _ _ _ _ _ _ q2285 q24 (Int.negSucc 9) (Int.negSucc 9) rfl
                                                             have q2287 := Oom.fuse_left _ _ _ _ _ _ q2286 q26 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q2288 := Oom.fuse_left _ _ _ _ _ _ q2287 q28 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2289 := Oom.fuse_left _ _ _ _ _ _ q2288 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2290 := Oom.fuse_cancel _ _ _ _ _ _ q2289 q2275 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2291 := Oom.fuse_both _ _ _ _ _ _ q2290 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2292 := Oom.fuse_cancel _ _ _ _ _ _ q2224 q22 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                             have q2293 := Oom.fuse_cancel _ _ _ _ _ _ q2292 q24 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                             have q2294 := Oom.fuse_cancel _ _ _ _ _ _ q2293 q26 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2295 := Oom.fuse_cancel _ _ _ _ _ _ q2294 q28 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2296 := Oom.fuse_cancel _ _ _ _ _ _ q2295 q455 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2297 := Oom.fuse_both _ _ _ _ _ _ q2296 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2300 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                                             have q2301 := Oom.binary_eq _ _ (Scale.T_eq c) (Binary.pow c.dT q2300)
                                                             have q2302 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q2300)
                                                             have q2303 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q2302)
                                                             have q2304 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q2300)
                                                             have q2305 := Binary.div (Binary.mul (Binary.pow c.h q2300) q2303) (Binary.pow 4 q2304)
                                                             have q2306 := Binary.mul q2301 (Oom.binary_eq _ _ (Scale.P_eq c) q2305)
                                                             have q2307 := Oom.binary_eq _ _ (Scale.H_eq c) (Binary.pow c.dH q2300)
                                                             have q2309 := fun (q2298 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q455 (Oom.dot (Int.ofNat 1) q477 (Oom.dot (Int.negSucc 0) q478 Oom.dotZ)))))
                                                               (q2299 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q477 Oom.dotZ))) => Oom.Laws.L_div_exact _ _ _ rfl (Oom.binary_eq _ _
                                                               (Scale.E_eq c) q2306) q2307 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q455 _ _ _ (@Oom.Order.step _ _ q478 q477 _ _ rfl) rfl) q2298) q2299
                                                             have q2310 := Oom.fuse_right _ _ _ _ _ _ q2255 q22 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                             have q2311 := Oom.fuse_right _ _ _ _ _ _ q2310 q24 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                             have q2312 := Oom.fuse_right _ _ _ _ _ _ q2311 q26 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q2313 := Oom.fuse_right _ _ _ _ _ _ q2312 q28 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q2314 := Oom.fuse_left _ _ _ _ _ _ q2313 q478 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2315 := Oom.fuse_left _ _ _ _ _ _ q2314 q477 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2316 := Oom.fuse_cancel _ _ _ _ _ _ q2315 q455 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2317 := Oom.fuse_both _ _ _ _ _ _ q2316 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2318 := Oom.fuse_left _ _ _ _ _ _ q2284 q22 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                                                             have q2319 := Oom.fuse_cancel _ _ _ _ _ _ q2318 q24 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                             have q2320 := Oom.fuse_left _ _ _ _ _ _ q2319 q26 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q2321 := Oom.fuse_left _ _ _ _ _ _ q2320 q28 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q2322 := Oom.fuse_left _ _ _ _ _ _ q2321 q478 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2323 := Oom.fuse_cancel _ _ _ _ _ _ q2322 q477 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2324 := Oom.fuse_both _ _ _ _ _ _ q2323 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2325 := Oom.fuse_cancel _ _ _ _ _ _ q2292 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2326 := Oom.fuse_cancel _ _ _ _ _ _ q2325 q28 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2327 := Oom.fuse_cancel _ _ _ _ _ _ q2326 q478 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2328 := Oom.fuse_both _ _ _ _ _ _ q2327 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2331 := fun (q2329 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q478 q514))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                                               (Scale.E_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q504 q478 _ q514 rfl) q2329)
                                                             have q2332 := Oom.fuse_right _ _ _ _ _ _ q2310 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2333 := Oom.fuse_right _ _ _ _ _ _ q2332 q28 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q2334 := Oom.fuse_left _ _ _ _ _ _ q2333 q504 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2335 := Oom.fuse_cancel _ _ _ _ _ _ q2334 q478 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2336 := Oom.fuse_both _ _ _ _ _ _ q2335 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2341 := fun (q2337 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q504 (Oom.dot (Int.negSucc 0) q511 (Oom.dot (Int.negSucc 0) q512 Oom.dotZ)))))
                                                               (q2338 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q512 Oom.dotZ))) (q2339 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                               (Int.negSucc 0) q511 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q504 _ _ _
                                                               (@Oom.Order.step _ _ q512 q511 _ _ rfl) rfl) q2337) q2338 q2339
                                                             have q2342 := Oom.fuse_left _ _ _ _ _ _ q2332 q512 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2343 := Oom.fuse_right _ _ _ _ _ _ q2342 q28 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q2344 := Oom.fuse_left _ _ _ _ _ _ q2343 q511 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2345 := Oom.fuse_cancel _ _ _ _ _ _ q2344 q504 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2346 := Oom.fuse_both _ _ _ _ _ _ q2345 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2347 := Oom.fuse_left _ _ _ _ _ _ q2292 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2348 := Oom.fuse_left _ _ _ _ _ _ q2347 q512 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2349 := Oom.fuse_cancel _ _ _ _ _ _ q2348 q28 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2350 := Oom.fuse_cancel _ _ _ _ _ _ q2349 q511 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2351 := Oom.fuse_both _ _ _ _ _ _ q2350 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2354 := fun (q2352 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q512 (Oom.dot (Int.negSucc 0) (Oom.L q530) Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                               (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q512 _ _ rfl) q2352)
                                                             have q2355 := Oom.fuse_right _ _ _ _ _ _ q19 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2356 := Oom.fuse_left _ _ _ _ _ _ q2355 (Oom.L q530) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2357 := Oom.fuse_cancel _ _ _ _ _ _ q2356 q512 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2358 := Oom.fuse_both _ _ _ _ _ _ q2357 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2359 := Oom.fuse_cancel _ _ _ _ _ _ q60 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2360 := Oom.fuse_cancel _ _ _ _ _ _ q2359 (Oom.L q530) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2361 := Oom.fuse_both _ _ _ _ _ _ q2360 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2362 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q530) (Oom.dot (Int.negSucc 0) q26 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _
                                                               (@Eq.refl ℕ q530))
                                                             have q2363 := Oom.fuse_pos _ _ _ _ _ _ q2361 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2362
                                                             have q2364 := Oom.fuse_neg _ _ _ _ _ _ q2358 rfl rfl rfl false false q2363
                                                             have q2365 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2354 q2364)
                                                             have q2366 := Oom.fuse_cancel _ _ _ _ _ _ q2359 q512 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2367 := Oom.fuse_both _ _ _ _ _ _ q2366 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2368 := Oom.fuse_pos _ _ _ _ _ _ q2367 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2365
                                                             have q2371 := fun (q2369 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q511 q556))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                                               (Scale.P_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q547 q511 _ q556 rfl) q2369)
                                                             have q2372 := Oom.fuse_right _ _ _ _ _ _ q2310 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2373 := Oom.fuse_left _ _ _ _ _ _ q2372 q547 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2374 := Oom.fuse_cancel _ _ _ _ _ _ q2373 q511 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2375 := Oom.fuse_both _ _ _ _ _ _ q2374 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             let q2378 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q553 Oom.dotZ)
                                                             have q2380 := fun (q2376 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q547 (Oom.dot (Int.ofNat 1) q553 q575)))) (q2377 : Oom.Miss false q2378) =>
                                                               Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul (Binary.pow c.h q2300) q2303) (Binary.pow 4 q2304) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q547 _ _ _
                                                               (@Oom.Order.step _ _ q554 q553 _ q575 rfl) rfl) q2376) q2377
                                                             have q2381 := Oom.fuse_left _ _ _ _ _ _ q2372 q554 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2382 := Oom.fuse_left _ _ _ _ _ _ q2381 q553 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                             have q2383 := Oom.fuse_cancel _ _ _ _ _ _ q2382 q547 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2384 := Oom.fuse_both _ _ _ _ _ _ q2383 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2385 := Oom.fuse_left _ _ _ _ _ _ q2224 q22 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                                                             have q2386 := Oom.fuse_left _ _ _ _ _ _ q2385 q28 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2387 := Oom.fuse_left _ _ _ _ _ _ q2386 q554 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2388 := Oom.fuse_cancel _ _ _ _ _ _ q2387 q553 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2389 := Oom.fuse_both _ _ _ _ _ _ q2388 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2390 := Oom.fuse_cancel _ _ _ _ _ _ q60 q22 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                             have q2391 := Oom.fuse_cancel _ _ _ _ _ _ q2390 q28 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2392 := Oom.fuse_cancel _ _ _ _ _ _ q2391 q554 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2393 := Oom.fuse_both _ _ _ _ _ _ q2392 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             let q2395 := Oom.dot (Int.negSucc 0) (Oom.L q544) Oom.dotZ
                                                             have q2399 := fun (q2394 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q554 (Oom.dot (Int.negSucc 0) q573 q2395)))) (q2396 : Oom.Miss false (Oom.dot
                                                               (Int.negSucc 0) Oom.dotU q2395)) (q2397 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q573 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q554 _ _ _ (@Oom.Order.step _ _ _ q573 _ q2395 rfl) rfl) q2394) q2396 q2397
                                                             have q2400 := Oom.fuse_right _ _ _ _ _ _ q19 q22 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                             have q2401 := Oom.fuse_right _ _ _ _ _ _ q2400 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2402 := Oom.fuse_left _ _ _ _ _ _ q2401 (Oom.L q544) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2403 := Oom.fuse_left _ _ _ _ _ _ q2402 q573 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2404 := Oom.fuse_cancel _ _ _ _ _ _ q2403 q554 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2405 := Oom.fuse_both _ _ _ _ _ _ q2404 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2406 := Oom.fuse_left _ _ _ _ _ _ q2390 q28 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2407 := Oom.fuse_left _ _ _ _ _ _ q2406 (Oom.L q544) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2408 := Oom.fuse_cancel _ _ _ _ _ _ q2407 q573 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2409 := Oom.fuse_both _ _ _ _ _ _ q2408 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2410 := Oom.fuse_cancel _ _ _ _ _ _ q60 q28 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2411 := Oom.fuse_cancel _ _ _ _ _ _ q2410 (Oom.L q544) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2412 := Oom.fuse_both _ _ _ _ _ _ q2411 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2413 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q544) (Oom.dot (Int.negSucc 0) q28 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _
                                                               (@Eq.refl ℕ q544))
                                                             have q2414 := Oom.fuse_pos _ _ _ _ _ _ q2412 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2413
                                                             have q2417 := fun (q2415 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q573 q641))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                                               (Scale.h_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q599 q573 _ q641 rfl) q2415)
                                                             have q2418 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                                             have q2419 := Oom.fuse_right _ _ _ _ _ _ q595 q22 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                                             have q2420 := Oom.fuse_left _ _ _ _ _ _ q2419 q597 (Int.negSucc 9999) (Int.negSucc 0) rfl
                                                             have q2421 := Oom.fuse_cancel _ _ _ _ _ _ q2420 q599 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2422 := Oom.fuse_both _ _ _ _ _ _ q2421 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2425 := fun (q2423 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q597 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ)))) =>
                                                               Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q597 _ _ rfl) q2423)
                                                             have q2426 := Oom.fuse_right _ _ _ _ _ _ q19 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2427 := Oom.fuse_left _ _ _ _ _ _ q2426 (Oom.L (2 ^ c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2428 := Oom.fuse_cancel _ _ _ _ _ _ q2427 q597 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2429 := Oom.fuse_both _ _ _ _ _ _ q2428 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2430 := Oom.fuse_cancel _ _ _ _ _ _ q60 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2431 := Oom.fuse_cancel _ _ _ _ _ _ q2430 (Oom.L (2 ^ c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2432 := Oom.fuse_both _ _ _ _ _ _ q2431 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2433 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q22 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _
                                                               (@Eq.refl ℕ (2 ^ c.dp)))
                                                             have q2434 := Oom.fuse_pos _ _ _ _ _ _ q2432 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2433
                                                             have q2435 := Oom.fuse_neg _ _ _ _ _ _ q2429 rfl rfl rfl false false q2434
                                                             have q2436 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2425 q2435)
                                                             have q2437 := Oom.fuse_cancel _ _ _ _ _ _ q2430 q597 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2438 := Oom.fuse_both _ _ _ _ _ _ q2437 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2439 := Oom.fuse_pos _ _ _ _ _ _ q2438 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2436
                                                             have q2440 := Oom.fuse_neg _ _ _ _ _ _ q2422 rfl rfl rfl false false q2439
                                                             have q2441 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q599 (Oom.dot (Int.negSucc 9999) q597 Oom.dotZ)))) _ q2418 q2440
                                                             have q2442 := Oom.fuse_cancel _ _ _ _ _ _ q2390 q599 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2443 := Oom.fuse_both _ _ _ _ _ _ q2442 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2444 := Oom.fuse_pos _ _ _ _ _ _ q2443 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2441)
                                                             have q2445 := Oom.fuse_left _ _ _ _ _ _ q2400 q599 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2446 := Oom.fuse_cancel _ _ _ _ _ _ q2445 q573 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2447 := Oom.fuse_both _ _ _ _ _ _ q2446 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2448 := Oom.fuse_neg _ _ _ _ _ _ q2447 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2444
                                                             have q2449 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2417 q2448)
                                                             have q2450 := Oom.fuse_pos _ _ _ _ _ _ q2409 rfl rfl rfl true _ q2414 q2449
                                                             have q2451 := Oom.fuse_neg _ _ _ _ _ _ q2405 rfl rfl rfl false false q2450
                                                             have q2452 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                             have q2453 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             have q2454 := Oom.fuse_right _ _ _ _ _ _ q2452 q20 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q2453
                                                             have q2455 := Oom.fuse_cancel _ _ _ _ _ _ q2454 q22 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2456 := Oom.fuse_both _ _ _ _ _ _ q2455 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2457 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                             have q2458 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             have q2459 := Oom.fuse_right _ _ _ _ _ _ q2457 (Oom.V c.dS) (Int.negSucc 999999999999999999)
                                                               (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q2458
                                                             have q2460 := Oom.fuse_cancel _ _ _ _ _ _ q2459 q20 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2461 := Oom.fuse_both _ _ _ _ _ _ q2460 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2462 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                             have q2463 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             have q2464 := Oom.fuse_right _ _ _ _ _ _ q2462 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q2463
                                                             have q2465 := Oom.fuse_cancel _ _ _ _ _ _ q2464 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                               (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2466 := Oom.fuse_both _ _ _ _ _ _ q2465 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2467 := Oom.fuse_nil (Int.ofNat 1)
                                                               (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q2468 := Oom.fuse_cancel _ _ _ _ _ _ q2467 (Oom.V c.M)
                                                               (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                                               (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2469 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             have q2470 := Oom.fuse_both _ _ _ _ _ _ q2468 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2469
                                                             have q2471 := Oom.fuse_pos _ _ _ _ _ _ q2470 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q68
                                                             have q2472 := Oom.fuse_pos _ _ _ _ _ _ q2466 rfl rfl rfl false _ q2471 q134
                                                             have q2473 := Oom.fuse_pos _ _ _ _ _ _ q2461 rfl rfl rfl false _ q2472 q149
                                                             have q2474 := Oom.fuse_pos _ _ _ _ _ _ q2456 rfl rfl rfl false _ q2473 q164
                                                             have q2475 := Oom.fuse_right _ _ _ _ _ _ q662 q22 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                             have q2476 := Oom.fuse_cancel _ _ _ _ _ _ q2475 q24 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2477 := Oom.fuse_both _ _ _ _ _ _ q2476 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2478 := Oom.fuse_pos _ _ _ _ _ _ q2477 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2474 q343
                                                             have q2479 := Oom.fuse_right _ _ _ _ _ _ q657 q24 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                             have q2480 := Oom.fuse_cancel _ _ _ _ _ _ q2479 q26 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                                             have q2481 := Oom.fuse_both _ _ _ _ _ _ q2480 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2482 := Oom.fuse_pos _ _ _ _ _ _ q2481 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2478 q358
                                                             have q2483 := Oom.fuse_right _ _ _ _ _ _ q60 q26 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                             have q2484 := Oom.fuse_cancel _ _ _ _ _ _ q2483 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2485 := Oom.fuse_both _ _ _ _ _ _ q2484 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2486 := Oom.fuse_pos _ _ _ _ _ _ q2485 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2482 q373
                                                             have q2487 := Oom.fuse_right _ _ _ _ _ _ q60 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2488 := Oom.fuse_cancel _ _ _ _ _ _ q2487 (Oom.L q544) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2489 := Oom.fuse_both _ _ _ _ _ _ q2488 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q2490 := Oom.fuse_pos _ _ _ _ _ _ q2489 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2486 q2413
                                                             let q2491 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q554 (Oom.dot (Int.negSucc 0) q28 (Oom.dot (Int.negSucc 9999) q22 Oom.dotZ)))
                                                             have q2492 := Oom.FM.Forward.constImp (Oom.Miss false q2491) _ q2490
                                                             have q2493 := Oom.fuse_pos _ _ _ _ _ _ q633 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q68
                                                             have q2494 := Oom.fuse_pos _ _ _ _ _ _ q629 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2493 q134
                                                             have q2495 := Oom.fuse_pos _ _ _ _ _ _ q625 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2494 q149
                                                             have q2496 := Oom.fuse_pos _ _ _ _ _ _ q621 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2495 q164
                                                             have q2497 := Oom.fuse_right _ _ _ _ _ _ q60 q22 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                             have q2498 := Oom.fuse_cancel _ _ _ _ _ _ q2497 q573 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2499 := Oom.fuse_both _ _ _ _ _ _ q2498 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q2500 := Oom.fuse_pos _ _ _ _ _ _ q2499 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2496 q2449
                                                             have q2501 := Oom.FM.Forward.constImp (Oom.Miss false q2491) _ q2500
                                                             have q2502 := Oom.FM.Forward.lift3 _ _ _ _ q2399 q2451 q2492 q2501
                                                             have q2503 := Oom.fuse_pos _ _ _ _ _ _ q2393 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2502)
                                                             have q2504 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                             have q2505 := Oom.fuse_right _ _ _ _ _ _ q698 q20 (Int.ofNat 4) (Int.negSucc 0) rfl
                                                             have q2506 := Oom.fuse_left _ _ _ _ _ _ q2505 (Oom.L c.s) (Int.ofNat 4) (Int.ofNat 1) rfl
                                                             have q2507 := Oom.fuse_cancel _ _ _ _ _ _ q2506 q553 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2508 := Oom.fuse_both _ _ _ _ _ _ q2507 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2509 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                                                             have q2510 := Oom.fuse_right _ _ _ _ _ _ q19 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2511 := Oom.fuse_left _ _ _ _ _ _ q2510 (Oom.L (2 ^ c.S)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2512 := Oom.fuse_cancel _ _ _ _ _ _ q2511 (Oom.L c.s) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2513 := Oom.fuse_both _ _ _ _ _ _ q2512 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2514 := Oom.fuse_cancel _ _ _ _ _ _ q60 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2515 := Oom.fuse_cancel _ _ _ _ _ _ q2514 (Oom.L (2 ^ c.S)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2516 := Oom.fuse_both _ _ _ _ _ _ q2515 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2517 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) (Oom.dot (Int.ofNat 1) q20 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _
                                                               (@Eq.refl ℕ (2 ^ c.S)))
                                                             have q2518 := Oom.fuse_pos _ _ _ _ _ _ q2516 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2517
                                                             have q2519 := Oom.fuse_neg _ _ _ _ _ _ q2513 rfl rfl rfl false false q2518
                                                             have q2520 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.s) (Oom.dot (Int.ofNat 1) (Oom.L
                                                               (2 ^ c.S)) Oom.dotZ)))) _ q2509 q2519
                                                             have q2521 := Oom.fuse_cancel _ _ _ _ _ _ q2514 (Oom.L c.s) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2522 := Oom.fuse_both _ _ _ _ _ _ q2521 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2523 := Oom.fuse_pos _ _ _ _ _ _ q2522 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2520)
                                                             have q2524 := Oom.fuse_neg _ _ _ _ _ _ q2508 rfl rfl rfl false false q2523
                                                             have q2525 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000) (Int.ofNat 1)
                                                             have q2526 := Oom.fuse_right _ _ _ _ _ _ q2525 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                             have q2527 := Oom.fuse_cancel _ _ _ _ _ _ q2526 (Oom.V c.dS) (Int.negSucc 3999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2528 := Oom.fuse_both _ _ _ _ _ _ q2527 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2529 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q2530 := Oom.fuse_cancel _ _ _ _ _ _ q2529 (Oom.V c.M) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                               (Int.ofNat 0))
                                                             have q2531 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             have q2532 := Oom.fuse_both _ _ _ _ _ _ q2530 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2531
                                                             have q2533 := Oom.fuse_pos _ _ _ _ _ _ q2532 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q68
                                                             have q2534 := Oom.fuse_pos _ _ _ _ _ _ q2528 rfl rfl rfl true _ q2533 q134
                                                             have q2535 := Oom.fuse_right _ _ _ _ _ _ q1121 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 3999999999999999999) rfl
                                                             have q2536 := Oom.fuse_cancel _ _ _ _ _ _ q2535 q20 (Int.negSucc 3) (Int.ofNat 1) rfl
                                                             have q2537 := Oom.fuse_both _ _ _ _ _ _ q2536 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2538 := Oom.fuse_pos _ _ _ _ _ _ q2537 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2534 q149
                                                             have q2539 := Oom.fuse_cancel _ _ _ _ _ _ q2255 q553 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2540 := Oom.fuse_both _ _ _ _ _ _ q2539 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q2541 := Oom.fuse_neg _ _ _ _ _ _ q2540 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2538
                                                             have q2542 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q553 (Oom.dot (Int.ofNat 4) (Oom.L c.s) Oom.dotZ))))
                                                               (Oom.Miss false q2378) _ q2504 q2524 q2541
                                                             have q2543 := Oom.fuse_pos _ _ _ _ _ _ q2389 rfl rfl rfl true _ q2503 (Oom.FM.Forward.toHolds _ _ q2542)
                                                             have q2544 := Oom.fuse_neg _ _ _ _ _ _ q2384 rfl rfl rfl false false q2543
                                                             have q2545 := Oom.fuse_right _ _ _ _ _ _ q60 q20 (Int.negSucc 3) (Int.negSucc 3) rfl
                                                             have q2546 := Oom.fuse_cancel _ _ _ _ _ _ q2545 q553 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2547 := Oom.fuse_both _ _ _ _ _ _ q2546 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q2548 := Oom.fuse_pos _ _ _ _ _ _ q2532 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q68
                                                             have q2549 := Oom.fuse_pos _ _ _ _ _ _ q2528 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2548 q134
                                                             have q2550 := Oom.fuse_pos _ _ _ _ _ _ q2537 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2549 q149
                                                             have q2551 := Oom.fuse_pos _ _ _ _ _ _ q2547 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2550 (Oom.FM.Forward.toHolds _ _ q721)
                                                             let q2552 := Oom.dot (Int.negSucc 9999) q22 (Oom.dot (Int.ofNat 4) q20 Oom.dotZ)
                                                             have q2553 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q547 (Oom.dot (Int.negSucc 0) q28 q2552)))) _ q2551
                                                             have q2554 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2380 q2544 q2553)
                                                             have q2555 := Oom.fuse_cancel _ _ _ _ _ _ q2292 q28 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2556 := Oom.fuse_cancel _ _ _ _ _ _ q2555 q547 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2557 := Oom.fuse_both _ _ _ _ _ _ q2556 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2558 := Oom.fuse_pos _ _ _ _ _ _ q2557 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2554
                                                             have q2559 := Oom.fuse_neg _ _ _ _ _ _ q2375 rfl rfl rfl false false q2558
                                                             have q2560 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2371 q2559)
                                                             have q2561 := Oom.fuse_pos _ _ _ _ _ _ q2351 rfl rfl rfl true _ q2368 q2560
                                                             have q2562 := Oom.fuse_neg _ _ _ _ _ _ q2346 rfl rfl rfl false false q2561
                                                             have q2563 := Oom.fuse_nil (Int.ofNat 1)
                                                               (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q2564 := Oom.fuse_cancel _ _ _ _ _ _ q2563 (Oom.V c.M)
                                                               (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                               (Int.ofNat 0))
                                                             have q2565 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             have q2566 := Oom.fuse_both _ _ _ _ _ _ q2564 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2565
                                                             have q2567 := Oom.fuse_pos _ _ _ _ _ _ q2566 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q68
                                                             have q2568 := Oom.fuse_right _ _ _ _ _ _ q2457 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                             have q2569 := Oom.fuse_cancel _ _ _ _ _ _ q2568 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                               (Int.ofNat 0))
                                                             have q2570 := Oom.fuse_both _ _ _ _ _ _ q2569 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2571 := Oom.fuse_pos _ _ _ _ _ _ q2570 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2567 q134
                                                             have q2572 := Oom.fuse_right _ _ _ _ _ _ q2452 (Oom.V c.dS) (Int.negSucc 999999999999999999)
                                                               (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                             have q2573 := Oom.fuse_cancel _ _ _ _ _ _ q2572 q20 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2574 := Oom.fuse_both _ _ _ _ _ _ q2573 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2575 := Oom.fuse_pos _ _ _ _ _ _ q2574 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2571 q149
                                                             have q2576 := Oom.fuse_right _ _ _ _ _ _ q662 q20 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                             have q2577 := Oom.fuse_cancel _ _ _ _ _ _ q2576 q22 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2578 := Oom.fuse_both _ _ _ _ _ _ q2577 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2579 := Oom.fuse_pos _ _ _ _ _ _ q2578 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2575 q164
                                                             have q2580 := Oom.fuse_right _ _ _ _ _ _ q657 q22 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                             have q2581 := Oom.fuse_cancel _ _ _ _ _ _ q2580 q24 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                                             have q2582 := Oom.fuse_both _ _ _ _ _ _ q2581 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2583 := Oom.fuse_pos _ _ _ _ _ _ q2582 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2579 q343
                                                             have q2584 := Oom.fuse_right _ _ _ _ _ _ q60 q24 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                             have q2585 := Oom.fuse_cancel _ _ _ _ _ _ q2584 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2586 := Oom.fuse_both _ _ _ _ _ _ q2585 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2587 := Oom.fuse_pos _ _ _ _ _ _ q2586 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2583 q358
                                                             have q2588 := Oom.fuse_right _ _ _ _ _ _ q60 q26 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2589 := Oom.fuse_cancel _ _ _ _ _ _ q2588 q512 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2590 := Oom.fuse_both _ _ _ _ _ _ q2589 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q2591 := Oom.fuse_pos _ _ _ _ _ _ q2590 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2587 q2365
                                                             let q2592 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q504 (Oom.dot (Int.negSucc 0) q28 (Oom.dot (Int.negSucc 0) q26 q2552)))
                                                             have q2593 := Oom.FM.Forward.constImp (Oom.Miss false q2592) _ q2591
                                                             have q2594 := Oom.fuse_right _ _ _ _ _ _ q60 q20 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                             have q2595 := Oom.fuse_right _ _ _ _ _ _ q2594 q22 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                             have q2596 := Oom.fuse_right _ _ _ _ _ _ q2595 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2597 := Oom.fuse_cancel _ _ _ _ _ _ q2596 q511 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2598 := Oom.fuse_both _ _ _ _ _ _ q2597 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q2599 := Oom.fuse_pos _ _ _ _ _ _ q746 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q68
                                                             have q2600 := Oom.fuse_pos _ _ _ _ _ _ q742 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2599 q134
                                                             have q2601 := Oom.fuse_pos _ _ _ _ _ _ q737 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2600 q149
                                                             have q2602 := Oom.fuse_pos _ _ _ _ _ _ q752 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2601 q164
                                                             have q2603 := Oom.fuse_pos _ _ _ _ _ _ q732 rfl rfl rfl false _ q2602 q343
                                                             have q2604 := Oom.fuse_pos _ _ _ _ _ _ q728 rfl rfl rfl false _ q2603 q358
                                                             have q2605 := Oom.fuse_pos _ _ _ _ _ _ q758 rfl rfl rfl false _ q2604 q373
                                                             have q2606 := Oom.fuse_pos _ _ _ _ _ _ q2598 rfl rfl rfl false _ q2605 q2560
                                                             have q2607 := Oom.FM.Forward.constImp (Oom.Miss false q2592) _ q2606
                                                             have q2608 := Oom.FM.Forward.lift3 _ _ _ _ q2341 q2562 q2593 q2607
                                                             have q2609 := Oom.fuse_cancel _ _ _ _ _ _ q2326 q504 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2610 := Oom.fuse_both _ _ _ _ _ _ q2609 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2611 := Oom.fuse_pos _ _ _ _ _ _ q2610 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2608)
                                                             have q2612 := Oom.fuse_neg _ _ _ _ _ _ q2336 rfl rfl rfl false false q2611
                                                             have q2613 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2331 q2612)
                                                             have q2614 := Oom.fuse_pos _ _ _ _ _ _ q2328 rfl rfl rfl true _ Oom.miss_zero q2613
                                                             have q2615 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.H_eq c))
                                                             have q2616 := Oom.fuse_right _ _ _ _ _ _ q19 q24 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                             have q2617 := Oom.fuse_left _ _ _ _ _ _ q2616 q821 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2618 := Oom.fuse_cancel _ _ _ _ _ _ q2617 q477 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2619 := Oom.fuse_both _ _ _ _ _ _ q2618 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2620 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
                                                             have q2621 := Oom.fuse_cancel _ _ _ _ _ _ q60 q24 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                             have q2622 := Oom.fuse_cancel _ _ _ _ _ _ q2621 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2623 := Oom.fuse_both _ _ _ _ _ _ q2622 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2624 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                             have q2625 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) (Oom.dot (Int.ofNat 10) q24 Oom.dotZ))) q2624
                                                             have q2626 := Oom.fuse_pos _ _ _ _ _ _ q2623 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2625
                                                             have q2627 := Oom.fuse_left _ _ _ _ _ _ q2616 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2628 := Oom.fuse_cancel _ _ _ _ _ _ q2627 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2629 := Oom.fuse_both _ _ _ _ _ _ q2628 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2630 := Oom.fuse_neg _ _ _ _ _ _ q2629 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2626
                                                             have q2631 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V c.dH) (Oom.dot (Int.ofNat 1) (Oom.V
                                                               (10 * c.dJ)) Oom.dotZ)))) _ q2620 q2630
                                                             have q2632 := Oom.fuse_cancel _ _ _ _ _ _ q2621 (Oom.V c.dH) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2633 := Oom.fuse_both _ _ _ _ _ _ q2632 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2634 := Oom.fuse_pos _ _ _ _ _ _ q2633 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2631)
                                                             have q2635 := Oom.fuse_left _ _ _ _ _ _ q2616 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2636 := Oom.fuse_cancel _ _ _ _ _ _ q2635 q821 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2637 := Oom.fuse_both _ _ _ _ _ _ q2636 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2638 := Oom.fuse_neg _ _ _ _ _ _ q2637 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2634
                                                             have q2639 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q821 (Oom.dot (Int.ofNat 1) (Oom.V c.dH) Oom.dotZ)))) _
                                                               (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dH))) q2638
                                                             have q2640 := Oom.fuse_cancel _ _ _ _ _ _ q2621 q821 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                             have q2641 := Oom.fuse_both _ _ _ _ _ _ q2640 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2642 := Oom.fuse_pos _ _ _ _ _ _ q2641 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2639)
                                                             have q2643 := Oom.fuse_neg _ _ _ _ _ _ q2619 rfl rfl rfl false false q2642
                                                             have q2644 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q477 (Oom.dot (Int.ofNat 1) q821 Oom.dotZ)))) _ q2615 q2643
                                                             have q2645 := Oom.fuse_pos _ _ _ _ _ _ q2324 rfl rfl rfl true _ q2614 (Oom.FM.Forward.toHolds _ _ q2644)
                                                             have q2646 := Oom.fuse_neg _ _ _ _ _ _ q2317 rfl rfl rfl false false q2645
                                                             have q2647 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
                                                             have q2648 := Oom.fuse_right _ _ _ _ _ _ q2647 q22 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999) rfl
                                                             have q2649 := Oom.fuse_cancel _ _ _ _ _ _ q2648 q24 (Int.negSucc 9) (Int.ofNat 1) rfl
                                                             have q2650 := Oom.fuse_both _ _ _ _ _ _ q2649 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2651 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000) (Int.ofNat 1)
                                                             have q2652 := Oom.fuse_right _ _ _ _ _ _ q2651 q20 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999) rfl
                                                             have q2653 := Oom.fuse_cancel _ _ _ _ _ _ q2652 q22 (Int.negSucc 9999999999999999999) (Int.ofNat 1) rfl
                                                             have q2654 := Oom.fuse_both _ _ _ _ _ _ q2653 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2655 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000) (Int.ofNat 1)
                                                             have q2656 := Oom.fuse_right _ _ _ _ _ _ q2655 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999999999999999) rfl
                                                             have q2657 := Oom.fuse_cancel _ _ _ _ _ _ q2656 q20 (Int.negSucc 9999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2658 := Oom.fuse_both _ _ _ _ _ _ q2657 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2659 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                             have q2660 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                             have q2661 := Oom.fuse_right _ _ _ _ _ _ q2659 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q2660
                                                             have q2662 := Oom.fuse_cancel _ _ _ _ _ _ q2661 (Oom.V c.dS) (Int.negSucc 9999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2663 := Oom.fuse_both _ _ _ _ _ _ q2662 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2664 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q2665 := Oom.fuse_cancel _ _ _ _ _ _ q2664 (Oom.V c.M)
                                                               (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2666 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             have q2667 := Oom.fuse_both _ _ _ _ _ _ q2665 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2666
                                                             have q2668 := Oom.fuse_pos _ _ _ _ _ _ q2667 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q68
                                                             have q2669 := Oom.fuse_pos _ _ _ _ _ _ q2663 rfl rfl rfl false _ q2668 q134
                                                             have q2670 := Oom.fuse_pos _ _ _ _ _ _ q2658 rfl rfl rfl false _ q2669 q149
                                                             have q2671 := Oom.fuse_pos _ _ _ _ _ _ q2654 rfl rfl rfl false _ q2670 q164
                                                             have q2672 := Oom.fuse_pos _ _ _ _ _ _ q2650 rfl rfl rfl false _ q2671 q343
                                                             have q2673 := Oom.fuse_right _ _ _ _ _ _ q60 q24 (Int.negSucc 9) (Int.negSucc 9) rfl
                                                             have q2674 := Oom.fuse_cancel _ _ _ _ _ _ q2673 q477 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2675 := Oom.fuse_both _ _ _ _ _ _ q2674 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q2676 := Oom.fuse_pos _ _ _ _ _ _ q2675 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2672 q854
                                                             have q2677 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q455 (Oom.dot (Int.negSucc 0) q28 (Oom.dot (Int.negSucc 0) q26
                                                               (Oom.dot (Int.ofNat 10) q24 q2552)))))) _ q2676
                                                             have q2678 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2309 q2646 q2677)
                                                             have q2679 := Oom.fuse_pos _ _ _ _ _ _ q2297 rfl rfl rfl true _ Oom.miss_zero q2678
                                                             have q2680 := Oom.fuse_right _ _ _ _ _ _ q19 q22 (Int.negSucc 199999) (Int.ofNat 200000) rfl
                                                             have q2681 := Oom.fuse_left _ _ _ _ _ _ q2680 (Oom.V (shield 200000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2682 := Oom.fuse_cancel _ _ _ _ _ _ q2681 q2275 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                             have q2683 := Oom.fuse_both _ _ _ _ _ _ q2682 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2684 := Oom.fuse_cancel _ _ _ _ _ _ q60 q22 (Int.ofNat 200000) (Int.negSucc 199999) rfl
                                                             have q2685 := Oom.fuse_cancel _ _ _ _ _ _ q2684 (Oom.V (shield 200000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2686 := Oom.fuse_both _ _ _ _ _ _ q2685 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                             have q2687 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 200000 * c.dp)) _ (shield_eq 200000)
                                                             have q2688 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 200000 * c.dp)) (Oom.dot (Int.negSucc 199999) q22 Oom.dotZ))) q2687
                                                             have q2689 := Oom.fuse_pos _ _ _ _ _ _ q2686 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2688
                                                             have q2690 := Oom.fuse_neg _ _ _ _ _ _ q2683 rfl rfl rfl false false q2689
                                                             have q2691 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2275 (Oom.dot (Int.negSucc 0) (Oom.V
                                                               (shield 200000 * c.dp)) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q2270)) q2690
                                                             have q2692 := Oom.fuse_pos _ _ _ _ _ _ q2291 rfl rfl rfl true _ q2679 (Oom.FM.Forward.toHolds _ _ q2691)
                                                             have q2693 := Oom.fuse_neg _ _ _ _ _ _ q2283 rfl rfl rfl false false q2692
                                                             have q2694 := Oom.fuse_right _ _ _ _ _ _ q2595 q24 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                             have q2695 := Oom.fuse_right _ _ _ _ _ _ q2694 q26 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2696 := Oom.fuse_right _ _ _ _ _ _ q2695 q28 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2697 := Oom.fuse_cancel _ _ _ _ _ _ q2696 q455 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2698 := Oom.fuse_both _ _ _ _ _ _ q2697 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q2699 := Oom.fuse_pos _ _ _ _ _ _ q879 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q68
                                                             have q2700 := Oom.fuse_pos _ _ _ _ _ _ q875 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2699 q134
                                                             have q2701 := Oom.fuse_pos _ _ _ _ _ _ q870 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2700 q149
                                                             have q2702 := Oom.fuse_pos _ _ _ _ _ _ q865 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2701 q164
                                                             have q2703 := Oom.fuse_pos _ _ _ _ _ _ q886 rfl rfl rfl false _ q2702 q343
                                                             have q2704 := Oom.fuse_pos _ _ _ _ _ _ q890 rfl rfl rfl false _ q2703 q358
                                                             have q2705 := Oom.fuse_pos _ _ _ _ _ _ q860 rfl rfl rfl false _ q2704 q373
                                                             have q2706 := Oom.fuse_pos _ _ _ _ _ _ q2698 rfl rfl rfl false _ q2705 q2678
                                                             let q2707 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2271 (Oom.dot (Int.negSucc 0) q28 (Oom.dot (Int.negSucc 0) q26 (Oom.dot (Int.ofNat 10) q24 (Oom.dot
                                                               (Int.negSucc 209999) q22 (Oom.dot (Int.ofNat 4) q20 Oom.dotZ))))))
                                                             have q2708 := Oom.FM.Forward.constImp (Oom.Miss false q2707) _ q2706
                                                             have q2709 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 200000) (Int.ofNat 1)
                                                             have q2710 := Oom.fuse_right _ _ _ _ _ _ q2709 q20 (Int.negSucc 999999999999999999) (Int.negSucc 199999999999999999999999) rfl
                                                             have q2711 := Oom.fuse_cancel _ _ _ _ _ _ q2710 q22 (Int.negSucc 199999) (Int.ofNat 1) rfl
                                                             have q2712 := Oom.fuse_both _ _ _ _ _ _ q2711 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2713 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 200000000000000000000000) (Int.ofNat 1)
                                                             have q2714 := Oom.fuse_right _ _ _ _ _ _ q2713 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 199999999999999999999999999999999999999999) rfl
                                                             have q2715 := Oom.fuse_cancel _ _ _ _ _ _ q2714 q20 (Int.negSucc 199999999999999999999999) (Int.ofNat 1) rfl
                                                             have q2716 := Oom.fuse_both _ _ _ _ _ _ q2715 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2717 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 200000000000000000000000000000000000000000) (Int.ofNat 1)
                                                             have q2718 := Oom.fuse_right _ _ _ _ _ _ q2717 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                               (Int.negSucc 199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                             have q2719 := Oom.fuse_cancel _ _ _ _ _ _ q2718 (Oom.V c.dS) (Int.negSucc 199999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2720 := Oom.fuse_both _ _ _ _ _ _ q2719 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                             have q2721 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               (Int.ofNat 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                             have q2722 := Oom.fuse_cancel _ _ _ _ _ _ q2721 (Oom.V c.M) (Int.negSucc 199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                               (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2723 := @Eq.refl ℤ (Int.negSucc 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                             have q2724 := Oom.fuse_both _ _ _ _ _ _ q2722 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2723
                                                             have q2725 := Oom.fuse_pos _ _ _ _ _ _ q2724 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q68
                                                             have q2726 := Oom.fuse_pos _ _ _ _ _ _ q2720 rfl rfl rfl false _ q2725 q134
                                                             have q2727 := Oom.fuse_pos _ _ _ _ _ _ q2716 rfl rfl rfl false _ q2726 q149
                                                             have q2728 := Oom.fuse_pos _ _ _ _ _ _ q2712 rfl rfl rfl false _ q2727 q164
                                                             have q2729 := Oom.fuse_right _ _ _ _ _ _ q60 q22 (Int.negSucc 199999) (Int.negSucc 199999) rfl
                                                             have q2730 := Oom.fuse_cancel _ _ _ _ _ _ q2729 q2275 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2731 := Oom.fuse_both _ _ _ _ _ _ q2730 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                             have q2732 := Oom.fuse_pos _ _ _ _ _ _ q2731 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2728 (Oom.FM.Forward.toHolds _ _ q2691)
                                                             have q2733 := Oom.FM.Forward.constImp (Oom.Miss false q2707) _ q2732
                                                             have q2734 := Oom.FM.Forward.lift3 _ _ _ _ q2279 q2693 q2708 q2733
                                                             have q2735 := Oom.fuse_cancel _ _ _ _ _ _ q2266 q2271 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                             have q2736 := Oom.fuse_both _ _ _ _ _ _ q2735 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2737 := Oom.fuse_pos _ _ _ _ _ _ q2736 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2734)
                                                             have q2738 := Oom.fuse_left _ _ _ _ _ _ q2259 q2271 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                             have q2739 := Oom.fuse_cancel _ _ _ _ _ _ q2738 q2252 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2740 := Oom.fuse_both _ _ _ _ _ _ q2739 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                             have q2741 := Oom.fuse_neg _ _ _ _ _ _ q2740 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2737
                                                             have q2742 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2273 q2741)
                                                             have q2743 := Oom.fuse_pos _ _ _ _ _ _ q2268 rfl rfl rfl true _ Oom.miss_zero q2742
                                                             have q2744 := Oom.fuse_neg _ _ _ _ _ _ q2262 rfl rfl rfl true true q2743
                                                             have q2748 := fun (q1 : Nat.lt (toll c (shield 200000)) q17) => have q2254 := (fun (q2251 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q32 (Oom.dot
                                                               (Int.negSucc 0) q2252 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q2252 q32 _ _ rfl) q2251) :);
                                                               have q2745 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2254 q2744) :); have q2746 := (Oom.fuse_pos _ _ _ _ _ _ q2230 rfl rfl rfl false _ q2250 q2745 :);
                                                               (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q32 (Oom.dot (Int.ofNat 1) q30 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                                  (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q32 (Oom.dot (Int.ofNat 1) q1926 Oom.dotZ)))) _ q18 q1921 q2223 q2746 :)
                                                             exact Nat.le_of_not_gt q2748)

end Validator

/-- Job product (without summing out scratch). -/
def verdict [Fintype I] (d : c.Dictionary) (x : c.Exterior) (u : c.Scratch)
    (jobs : I → c.Job) : ℚ :=
  ∏ i, ((jobs i).eval d x u : ℚ)

lemma yes_and (P Q : Prop) : yes (P ∧ Q) = yes P * yes Q := by
  by_cases h : P <;> simp [h, yes]

lemma verdict_concat {J : Type} [Fintype I] [Fintype J] (d : c.Dictionary) (x u)
    (a : I → c.Job) (b : J → c.Job) :
    verdict d x u (concat a b) = verdict d x u a * verdict d x u b := by
  rw [verdict, Fintype.prod_sum_type]; rfl

lemma audit_eq [Fintype I] (d : c.Dictionary) (x u) (P : Prop) (jobs : I → c.Job) :
    audit d x u (P, jobs) = yes P * verdict d x u jobs := by
  by_cases h : P <;> simp [audit, verdict, h, yes]

/-- Job verdict in terms of abstract marks as long as scratch access matches. -/
lemma Validator.Need.eval {v : Validator c A S K}
    {test : A → Y → (S → Bits c.q) → Mark K} {d}
    (h : v.Need test d) [Fintype I] (x u args r src)
    (raw : I → Y → Mark K)
    (eqn : ∀ i y, test (args i) y (u ∘ src i) = raw i y) :
    verdict d x u (v.jobs args r src) = yes (∀ i, Claims (raw i) (r i)) := by
  unfold Validator.Need at h
  simp_rw [verdict, Validator.jobs, h, cast_bitSign, eqn, prod_yes]

/-- Reindex a sum supported on uniquely constructed branches. -/
lemma sum_pay {B D : Type} [Fintype B] [Fintype D]
    (write : D → B) (decode : B → D) (left : Function.LeftInverse decode write)
    (wins : D → Prop) (value : B → ℚ) :
    (∑ b, if wins (decode b) ∧ b = write (decode b) then value b else 0) =
      ∑ d, if wins d then value (write d) else 0 := by
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun b _ => decode b) (fun d _ => write d) ?_ ?_ ?_ ?_ ?_
    <;> simp [left _]
    <;> grind

lemma short_of_width (B : Type) [Bus B] [Finite (Pin B)] (n : ℕ) (h : width B ≤ n) :
    Nat.clog 2 (Nat.card B) ≤ n := by (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1 qi2
                                       let q2 := Oom.L (Nat.clog 2 (Nat.card B))
                                       have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                       have q4 := Oom.fuse_right _ _ _ _ _ _ q3 (Oom.L (width B)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have q5 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L (Nat.clog 2 (2 ^ width B))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have q6 := Oom.fuse_cancel _ _ _ _ _ _ q5 q2 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q7 := Oom.fuse_both _ _ _ _ _ _ q6 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                       have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L (width B)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q10 := Oom.fuse_cancel _ _ _ _ _ _ q9 (Oom.L (Nat.clog 2 (2 ^ width B))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q12 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 ^ width B))) (Oom.dot (Int.ofNat 1) (Oom.L (width B)) Oom.dotZ)))
                                         (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.C.two _)))
                                       have q13 := Oom.fuse_pos _ _ _ _ _ _ q11 rfl rfl rfl true _ Oom.miss_zero q12
                                       have q14 := Oom.fuse_neg _ _ _ _ _ _ q7 rfl rfl rfl false false q13
                                       have q15 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L (width B)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have q16 := Oom.fuse_right _ _ _ _ _ _ q15 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q2 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q21 := fun (q19 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L n) (Oom.dot (Int.negSucc 0) (Oom.L (width B)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ h
                                         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q19)
                                       have q22 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L (width B)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have q25 := Oom.fuse_pos _ _ _ _ _ _ q24 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q21)
                                       have q31 := fun (q1 : Nat.lt n (Nat.clog 2 (Nat.card B))) => have q28 := (fun (q26 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2 (Oom.dot (Int.negSucc 0)
                                         (Oom.L n) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q2 _ _ rfl) q26) :); have q29 := (Oom.fuse_pos _ _ _ _ _ _ q18 rfl rfl rfl false _ q25
                                         (Oom.FM.Forward.toHolds _ _ q28) :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2
                                                                                 (2 ^ width B))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.Push.cLog _ _ (@Bus.card B _ qi2))) q14 q29 :)
                                       exact Nat.le_of_not_gt q31)

/-- Recover the last field of a private word. -/
def field {B D : Type} (write : B × D ↪ Word c) (defaultVal : D) : Word c → D :=
  Function.extend write Prod.snd fun _ => defaultVal

lemma field_write {B D : Type} (write : B × D ↪ Word c) (e : D) (b : B) (d : D) :
    field write e (write (b, d)) = d := write.injective.extend_apply ..

end OAI.NumberTheory.HeckeWeil.Flats.Press
