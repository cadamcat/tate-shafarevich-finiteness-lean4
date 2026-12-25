-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Scan

/-! A standard metadata verification job: all local tests, and sums must match a report. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Classical

variable (c : Scale)

/-- Report digit bound. -/
def rad := c.H ^ 8

/-- Claimed sums. -/
abbrev Report (K : Type) := K → Fin (rad c)

/-- Per lap: test result and statistics. -/
abbrev Mark (K : Type) := Prop × (K → ℕ)

variable {c : Scale} {I K : Type}

/-- The statistics pass and match the claimed sums. -/
def Claims [Fintype I] (f : I → Mark K) (r : Report c K) : Prop :=
  (∀ i, (f i).1) ∧ ∀ k, (r k).val = ∑ i, (f i).2 k

/-- Success indicator. -/
def bitSign (P : Prop) : SignType := if P then 1 else 0

namespace Check

/-- Lap statistics with failure indicator. -/
def data (m : Mark K) : Option K → ℕ
  | none => if m.1 then 0 else 1
  | some k => m.2 k

/-- Cap at overflow value. -/
def clip (c : Scale) (a : Option K → ℕ) (k : Option K) : Fin (rad c + 1) :=
  ⟨min (a k) (rad c), by omega⟩

/-- Accumulate clipped sums. -/
def step (b : Option K → Fin (rad c + 1)) (a : Option K → ℕ) :=
  clip c fun k => (b k).val + a k

lemma step_eq (a a' : Option K → ℕ) : step (clip c a) a' = clip c (a + a') := by
  funext k
  exact Fin.ext (by simp [step, clip]; omega)

/-- Test all sums (no overflow can pass). -/
def finish (r : Report c K) (b : Option K → Fin (rad c + 1)) :=
  bitSign ((b none).val = 0 ∧ ∀ k, (r k).val = (b (some k)).val)

lemma finish_clip [Fintype I] (r : Report c K) (f : I → Mark K) :
    finish r (clip c (∑ i, data (f i))) = bitSign (Claims f r) := by
  have pos : 0 < rad c := by (set_option backward.isDefEq.respectTransparency false in
                              have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                              have q6 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (rad c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q7 := Oom.fuse_cancel _ _ _ _ _ _ q6 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q8 := Oom.fuse_both _ _ _ _ _ _ q7 Oom.dotU (Int.ofNat 0) (Int.negSucc 79999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                (Int.ofNat 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                              let q10 := Oom.L (c.H ^ 8)
                              have q12 := fun (q9 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (rad c)) (Oom.dot (Int.negSucc 0) q10 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ (rad c) (@Eq.refl ℕ
                                (c.H ^ 8 :))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q10 _ _ _ rfl) q9)
                              have q13 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.H ^ 8 :)) _ (@Eq.refl ℕ 8) (@Eq.refl Bool true)
                              have q14 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 8)
                              have q15 := Oom.fuse_left _ _ _ _ _ _ q14 (Oom.L c.H) (Int.negSucc 7) (Int.negSucc 0) rfl
                              have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.ofNat 0) (Int.negSucc 79999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                              have q20 := fun (q18 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dH)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                (Oom.eq_bwd _ _ (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q18)
                              have q21 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH :))
                              let q23 := Oom.V (10 * c.dJ)
                              have q25 := fun (q22 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dH) (Oom.dot (Int.negSucc 0) q23 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q23 _ _ _ rfl) q22)
                              have q26 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                              have q27 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10)
                              have q28 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.V c.dJ) (Int.negSucc 9) (Int.negSucc 0) rfl
                              have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q23 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                              let q32 := Oom.V (shield 1000000000000000000 * c.dp)
                              have q34 := fun (q31 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) q32 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q32 _ _ _ rfl) q31)
                              have q35 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                              have q36 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.V c.dp) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                              have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q38 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                              have q39 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q38
                              let q41 := Oom.V (shield 1000000000000000000 * c.S)
                              have q43 := fun (q40 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dp) (Oom.dot (Int.negSucc 0) q41 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q41 _ _ _ rfl) q40)
                              let q45 := Oom.V (shield 1000000000000000000 * c.dS)
                              have q47 := fun (q44 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q45 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q45 _ _ _ rfl) q44)
                              let q49 := Oom.V (shield 1000000000000000000 * c.R)
                              have q51 := fun (q48 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q49 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q49 _ _ _ rfl) q48)
                              let q53 := Oom.V (shield 1000000000000000000 * c.R0)
                              have q55 := fun (q52 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q53 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q53 _ _ _ rfl) q52)
                              have q56 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                              have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                              let q60 := Oom.V (shield 1000000000000000000 * c.M)
                              have q62 := fun (q59 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q60 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q60 _ _ _ rfl) q59)
                              have q63 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                              have q67 := fun (q65 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q65)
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
                              have q97 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q96
                              have q98 := Oom.fuse_neg _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q93
                              have q99 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q53 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q98
                              have q100 := Oom.fuse_cancel _ _ _ _ _ _ q56 q53 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                              have q102 := Oom.fuse_pos _ _ _ _ _ _ q101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q99)
                              have q103 := Oom.fuse_left _ _ _ _ _ _ q5 q53 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q96
                              have q106 := Oom.fuse_neg _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q102
                              have q107 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q55 q106)
                              have q108 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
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
                              have q148 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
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
                              have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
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
                              have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                              have q166 := Oom.fuse_pos _ _ _ _ _ _ q165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q163)
                              have q167 := Oom.fuse_left _ _ _ _ _ _ q5 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q38
                              have q170 := Oom.fuse_neg _ _ _ _ _ _ q169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q166
                              have q171 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q34 q170)
                              have q172 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                              have q174 := Oom.fuse_pos _ _ _ _ _ _ q173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q171
                              have q175 := Oom.fuse_neg _ _ _ _ _ _ q30 rfl rfl rfl false false q174
                              have q176 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q23 (Oom.dot (Int.negSucc 9) (Oom.V c.dJ) Oom.dotZ)))) _ q26 q175
                              have q177 := Oom.fuse_cancel _ _ _ _ _ _ q56 q23 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                              have q179 := Oom.fuse_pos _ _ _ _ _ _ q178 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q176)
                              have q180 := Oom.fuse_left _ _ _ _ _ _ q5 q23 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q182 := @Eq.refl ℤ (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                              have q183 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q182
                              have q184 := Oom.fuse_neg _ _ _ _ _ _ q183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q179
                              have q185 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q25 q184)
                              have q186 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.V c.dH) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                              have q188 := Oom.fuse_pos _ _ _ _ _ _ q187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q185
                              have q189 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 (Oom.L (2 ^ c.dH) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                              have q192 := Oom.fuse_neg _ _ _ _ _ _ q191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q188
                              have q193 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dH)) (Oom.dot (Int.negSucc 0) (Oom.V c.dH) Oom.dotZ))) :) _ q21 q192
                              have q194 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.L (2 ^ c.dH) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                              have q196 := Oom.fuse_pos _ _ _ _ _ _ q195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q193)
                              have q197 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (2 ^ c.dH) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q182
                              have q200 := Oom.fuse_neg _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q196
                              have q201 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q20 q200)
                              have q202 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.L c.H) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                              have q204 := Oom.fuse_pos _ _ _ _ _ _ q203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q201
                              have q205 := Oom.fuse_neg _ _ _ _ _ _ q17 rfl rfl rfl false false q204
                              have q206 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 7) (Oom.L c.H) Oom.dotZ)))) _ q13 q205
                              have q207 := Oom.fuse_cancel _ _ _ _ _ _ q56 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.ofNat 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                (Int.negSucc 79999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                              have q209 := Oom.fuse_pos _ _ _ _ _ _ q208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q206)
                              have q210 := Oom.fuse_left _ _ _ _ _ _ q5 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 (Oom.L (rad c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q212 := @Eq.refl ℤ (Int.ofNat 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                              have q213 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.negSucc 79999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                (Int.ofNat 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q212
                              have q214 := Oom.fuse_neg _ _ _ _ _ _ q213 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q209
                              have q215 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q12 q214)
                              have q216 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.L (rad c)) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.ofNat 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                (Int.negSucc 79999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                              have q218 := Oom.fuse_pos _ _ _ _ _ _ q217 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q215
                              have q219 := Oom.fuse_neg _ _ _ _ _ _ q8 rfl rfl rfl false false q218
                              have q221 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                              have q222 := Oom.fuse_cancel _ _ _ _ _ _ q221 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q223 := @Eq.refl ℤ (Int.negSucc 80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                              have q224 := Oom.fuse_both _ _ _ _ _ _ q222 Oom.dotU (Int.negSucc 0)
                                (Int.negSucc 79999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q223
                              have q226 := fun (q1 : Nat.le (rad c) 0) => have q4 := (fun (q2 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) (Oom.L (rad c)) Oom.dotZ)))) =>
                                Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q2) :); have q220 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q4 q219) :);
                                have q225 := (Oom.fuse_pos _ _ _ _ _ _ q224 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q220 :); (Oom.Laws.L_zeroRow _ rfl q225 :)
                              exact Nat.lt_of_not_ge q226)
  simp only [finish, clip, Finset.sum_apply, data, Claims]
  congr 1
  apply propext
  apply and_congr
  · rw [show ∀ x, min x (rad c) = 0 ↔ x = 0 by omega]
    simp
  · exact forall_congr' fun k => by omega

end Check

open Check

/-- Lap query budget in terminal evaluation. -/
def maxLap (c : Scale) := c.p ^ ⌜3000⌝

/-- Query budget per verification lap. -/
def probe (c : Scale) := c.p ^ ⌜256⌝

/-- Verify by scanning, counting failures and adding statistics (all clipped). -/
lemma scan_check [Fintype I] [Finite K]
    (r : Report c K) (f : I → Inbox c → Mark K)
    (hf : ∀ i, Read (f i) (fun _ => probe c))
    (hi : Nat.card I ≤ c.q / c.p ^ ⌜300⌝)
    (hk : Nat.card K ≤ c.p ^ ⌜32⌝) :
    ∃ p : c.Processor, ∀ ar x, 1 ≤ ar →
      p.eval ar x = bitSign (Claims (fun i => f i x) r) := by
  obtain ⟨p, hp⟩ := scan (clip c) step step_eq (finish r) _ _
    (fun i => (hf i).map data) (probe c) (by
      apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       let q2 := 2 ^ probe c
       let q3 := 1 + Nat.card I * q2
       let q4 := rad c + 1
       let q5 := Nat.clog 2 (q3 * Nat.card (Option K → Fin q4))
       let q6 := Oom.L q5
       have q7 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
       let q8 := Oom.V c.dp
       have q9 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.ofNat 256) (Int.negSucc 255) rfl
       let q10 := Nat.clog 2 q3
       let q11 := Nat.clog 2 (Nat.card (Option K → Fin q4))
       let q12 := Oom.L (q10 + q11)
       have q13 := Oom.fuse_left _ _ _ _ _ _ q9 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q15 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) rfl
       have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
       have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q8 (Int.negSucc 255) (Int.ofNat 256) rfl
       have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
       let q20 := Nat.clog 2 (Nat.card I * q2)
       let q21 := max (Nat.clog 2 1) q20
       have q22 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q21 + 1)))
       have q23 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
       have q24 := Oom.fuse_left _ _ _ _ _ _ q23 q8 (Int.negSucc 255) (Int.negSucc 127) rfl
       have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q27 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128) (Int.ofNat 1)
       have q28 := Oom.fuse_right _ _ _ _ _ _ q27 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 127999999999999999999999999999999999999) rfl
       have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q8 (Int.negSucc 127) (Int.ofNat 1) rfl
       have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       let q32 := Oom.V (shield 1000000000000000000 * c.R)
       have q34 := fun (q31 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q32 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q32 _ _ _ rfl) q31)
       have q35 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
       have q36 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
       have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q38 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
       have q39 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q38
       let q41 := Oom.V (shield 1000000000000000000 * c.R0)
       have q43 := fun (q40 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q41 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q41 _ _ _ rfl) q40)
       have q44 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
       let q47 := Oom.V (shield 1000000000000000000 * c.M)
       have q49 := fun (q46 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q47 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q47 _ _ _ rfl) q46)
       have q50 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
       have q54 := fun (q52 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q52)
       have q55 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
       have q56 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q55)
       have q57 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
       have q59 := Oom.fuse_pos _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q56
       have q60 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
       have q63 := Oom.fuse_neg _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q59
       have q64 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q54 q63)
       have q65 := Oom.fuse_pos _ _ _ _ _ _ q51 rfl rfl rfl true _ Oom.miss_zero q64
       have q66 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
       have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q68 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
       have q69 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q68
       have q70 := Oom.fuse_neg _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q65
       have q71 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q47 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (@shield_eq _)) q70
       have q72 := Oom.fuse_cancel _ _ _ _ _ _ q16 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
       have q74 := Oom.fuse_pos _ _ _ _ _ _ q73 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q71)
       have q75 := Oom.fuse_left _ _ _ _ _ _ q7 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q76 := Oom.fuse_cancel _ _ _ _ _ _ q75 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q68
       have q78 := Oom.fuse_neg _ _ _ _ _ _ q77 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q74
       have q79 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q49 q78)
       have q80 := Oom.fuse_pos _ _ _ _ _ _ q45 rfl rfl rfl true _ Oom.miss_zero q79
       have q81 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
       have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q41 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q83 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
       have q84 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q83
       have q85 := Oom.fuse_neg _ _ _ _ _ _ q84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q80
       have q86 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q41 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (@shield_eq _)) q85
       have q87 := Oom.fuse_cancel _ _ _ _ _ _ q16 q41 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q88 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
       have q89 := Oom.fuse_pos _ _ _ _ _ _ q88 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q86)
       have q90 := Oom.fuse_left _ _ _ _ _ _ q7 q41 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q83
       have q93 := Oom.fuse_neg _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q89
       have q94 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q43 q93)
       have q95 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
       have q97 := Oom.fuse_pos _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q94
       have q98 := Oom.fuse_neg _ _ _ _ _ _ q39 rfl rfl rfl false false q97
       have q99 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q32 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (@shield_eq _)) q98
       have q100 := Oom.fuse_cancel _ _ _ _ _ _ q16 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 0) rfl
       have q102 := Oom.fuse_pos _ _ _ _ _ _ q101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q99)
       have q103 := Oom.fuse_left _ _ _ _ _ _ q7 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q38
       have q106 := Oom.fuse_neg _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q102
       have q107 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q34 q106)
       have q108 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128000000000000000000000000000000000000) (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q109 := Oom.fuse_cancel _ _ _ _ _ _ q108 (Oom.V c.dS) (Int.negSucc 127999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q110 := @Eq.refl ℤ (Int.negSucc 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q111 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q110
       have q112 := Oom.fuse_pos _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q107
       let q114 := Oom.V (shield 1000000000000000000 * c.S)
       have q116 := fun (q113 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) q114 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q114 q8 _ _ rfl) q113)
       have q117 := Oom.fuse_right _ _ _ _ _ _ q7 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
       have q118 := Oom.fuse_left _ _ _ _ _ _ q117 q114 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 q8 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q121 := Oom.fuse_right _ _ _ _ _ _ q35 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
       have q122 := Oom.fuse_left _ _ _ _ _ _ q121 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
       have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 q114 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q127 := fun (q125 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dS)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q125)
       have q128 := Oom.fuse_right _ _ _ _ _ _ q7 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
       have q129 := Oom.fuse_left _ _ _ _ _ _ q128 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q130 := Oom.fuse_cancel _ _ _ _ _ _ q129 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q132 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V c.dS) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
       have q133 := Oom.fuse_cancel _ _ _ _ _ _ q132 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q135 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dS)) (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))
         (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
       have q136 := Oom.fuse_pos _ _ _ _ _ _ q134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q135
       have q137 := Oom.fuse_neg _ _ _ _ _ _ q131 rfl rfl rfl false false q136
       have q138 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q127 q137)
       have q139 := Oom.fuse_cancel _ _ _ _ _ _ q132 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q140 := Oom.fuse_both _ _ _ _ _ _ q139 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q141 := Oom.fuse_pos _ _ _ _ _ _ q140 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q138
       have q142 := Oom.fuse_neg _ _ _ _ _ _ q124 rfl rfl rfl false false q141
       have q143 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q114 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (shield_eq 1000000000000000000)) q142
       have q144 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V c.dS) (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
       have q145 := Oom.fuse_cancel _ _ _ _ _ _ q144 q114 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q147 := Oom.fuse_pos _ _ _ _ _ _ q146 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q143)
       have q148 := Oom.fuse_neg _ _ _ _ _ _ q120 rfl rfl rfl false false q147
       have q149 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q116 q148)
       have q150 := Oom.fuse_pos _ _ _ _ _ _ q30 rfl rfl rfl true _ q112 q149
       have q151 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
       have q152 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q153 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q155 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
       have q157 := Oom.fuse_pos _ _ _ _ _ _ q156 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
       have q158 := Oom.fuse_neg _ _ _ _ _ _ q154 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q157
       have q159 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q151)) q158
       have q160 := Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl true _ q150 (Oom.FM.Forward.toHolds _ _ q159)
       have q161 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
       let q162 := Oom.L q21
       have q163 := Oom.fuse_cancel _ _ _ _ _ _ q161 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q164 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q165 := Oom.fuse_neg _ _ _ _ _ _ q164 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q160
       let q166 := Nat.clog 2 q2
       have q167 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 (Nat.card I) + q166))
       have q168 := Oom.fuse_right _ _ _ _ _ _ q23 (Oom.V c.dS) (Int.ofNat 2) (Int.ofNat 1) rfl
       have q169 := Oom.fuse_left _ _ _ _ _ _ q168 q8 (Int.negSucc 255) (Int.negSucc 127) rfl
       have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 (Oom.L (Nat.clog 2 (Nat.card I))) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 4))
       have q172 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 127999999999999999999999999999999999999) (Int.ofNat 127999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999999999999999999998)
       have q173 := Oom.fuse_cancel _ _ _ _ _ _ q172 (Oom.V c.dS) (Int.negSucc 127999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q174 := @Eq.refl ℤ (Int.negSucc 127999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999999999999999999997)
       have q175 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q174
       have q176 := Oom.fuse_pos _ _ _ _ _ _ q175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q107
       have q177 := Oom.fuse_both _ _ _ _ _ _ q27 (Oom.V c.dS) (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 127999999999999999999999999999999999998) rfl
       have q178 := Oom.fuse_cancel _ _ _ _ _ _ q177 q8 (Int.negSucc 127) (Int.ofNat 1) rfl
       have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
       have q180 := Oom.fuse_pos _ _ _ _ _ _ q179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q176 q149
       have q181 := Oom.fuse_right _ _ _ _ _ _ q7 (Oom.V c.dS) (Int.ofNat 2) (Int.negSucc 1) rfl
       let q182 := Oom.L (Nat.clog 2 (c.q / c.p ^ shield 300))
       have q183 := Oom.fuse_left _ _ _ _ _ _ q181 q182 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q184 := Oom.fuse_cancel _ _ _ _ _ _ q183 (Oom.L (Nat.clog 2 (Nat.card I))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q185 := Oom.fuse_both _ _ _ _ _ _ q184 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
       have q186 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.q_eq c)))
       have q187 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.H_eq c)))
       have q188 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dH))
       have q189 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
       let q191 := Oom.L (10 * c.dJ)
       have q193 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (10 * c.dJ))
       have q195 := fun (q190 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q191 (Oom.dot (Int.ofNat 1) (Oom.L c.dJ) (Oom.dot (Int.ofNat 1) (Oom.L 10) Oom.dotZ))))) (q192 : Oom.Miss false (Oom.dot
         (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q191 Oom.dotZ))) => And.left q193 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q191 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q190) q192
       have q196 := Oom.fuse_left _ _ _ _ _ _ q181 (Oom.L 10) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q197 := Oom.fuse_left _ _ _ _ _ _ q196 (Oom.L c.dJ) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 q191 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
       have q200 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V c.dS) (Int.negSucc 1) (Int.ofNat 2) rfl
       have q201 := Oom.fuse_left _ _ _ _ _ _ q200 (Oom.L 10) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q202 := Oom.fuse_cancel _ _ _ _ _ _ q201 (Oom.L c.dJ) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
       have q204 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dJ_eq c))
       have q205 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.S ^ 2 :)) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
       have q206 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
       have q207 := Oom.fuse_right _ _ _ _ _ _ q206 (Oom.V c.dS) (Int.ofNat 2) (Int.negSucc 0) rfl
       have q208 := Oom.fuse_left _ _ _ _ _ _ q207 (Oom.L c.S) (Int.ofNat 2) (Int.ofNat 1) rfl
       let q209 := Oom.L (c.S ^ 2)
       have q210 := Oom.fuse_cancel _ _ _ _ _ _ q208 q209 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q211 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q212 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.S_eq c))
       have q213 := Oom.fuse_right _ _ _ _ _ _ q7 (Oom.V c.dS) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q214 := Oom.fuse_left _ _ _ _ _ _ q213 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q215 := Oom.fuse_cancel _ _ _ _ _ _ q214 (Oom.L c.S) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q217 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q218 := Oom.fuse_cancel _ _ _ _ _ _ q217 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q220 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS :))
       have q221 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dS)) (Oom.dot (Int.ofNat 1) (Oom.V c.dS) Oom.dotZ)) :) q220
       have q222 := Oom.fuse_pos _ _ _ _ _ _ q219 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q221
       have q223 := Oom.fuse_neg _ _ _ _ _ _ q216 rfl rfl rfl false false q222
       have q224 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.S) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dS)) Oom.dotZ))) :) _ q212 q223
       have q225 := Oom.fuse_cancel _ _ _ _ _ _ q217 (Oom.L c.S) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q226 := Oom.fuse_both _ _ _ _ _ _ q225 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q227 := Oom.fuse_pos _ _ _ _ _ _ q226 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q224)
       have q228 := Oom.fuse_neg _ _ _ _ _ _ q211 rfl rfl rfl false false q227
       have q229 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000001)
       have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 (Oom.V c.dS) (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q231 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000)
       have q232 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q231
       have q233 := Oom.fuse_pos _ _ _ _ _ _ q232 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q107
       have q234 := Oom.fuse_cancel _ _ _ _ _ _ q181 q209 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q236 := Oom.fuse_neg _ _ _ _ _ _ q235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q233
       have q237 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q209 (Oom.dot (Int.ofNat 2) (Oom.L c.S) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
         (Int.negSucc 0) q209 Oom.dotZ))) _ q205 q228 q236
       have q238 := Oom.fuse_cancel _ _ _ _ _ _ q200 q209 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q239 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q240 := Oom.fuse_pos _ _ _ _ _ _ q239 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q237)
       have q241 := Oom.fuse_left _ _ _ _ _ _ q181 q209 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q242 := Oom.fuse_cancel _ _ _ _ _ _ q241 (Oom.L c.dJ) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q243 := Oom.fuse_both _ _ _ _ _ _ q242 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q244 := Oom.fuse_neg _ _ _ _ _ _ q243 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q240
       have q245 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dJ) (Oom.dot (Int.ofNat 1) q209 Oom.dotZ)))) _ q204 q244
       have q246 := Oom.fuse_pos _ _ _ _ _ _ q203 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q16 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
         (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 10 rfl 4 (@Eq.refl Bool true)))) (Oom.FM.Forward.toHolds _ _ q245)
       have q247 := Oom.fuse_neg _ _ _ _ _ _ q199 rfl rfl rfl false false q246
       have q248 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000005)
       have q249 := Oom.fuse_cancel _ _ _ _ _ _ q248 (Oom.V c.dS) (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q250 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000004)
       have q251 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.negSucc 4) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q250
       have q252 := Oom.fuse_pos _ _ _ _ _ _ q251 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q107
       have q253 := Oom.fuse_cancel _ _ _ _ _ _ q181 q191 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.negSucc 4) rfl
       have q255 := Oom.fuse_neg _ _ _ _ _ _ q254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q252
       have q256 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q195 q247 q255)
       have q257 := Oom.fuse_cancel _ _ _ _ _ _ q200 q191 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
       have q259 := Oom.fuse_pos _ _ _ _ _ _ q258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q256
       have q260 := Oom.fuse_left _ _ _ _ _ _ q181 q191 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q261 := Oom.fuse_cancel _ _ _ _ _ _ q260 (Oom.L c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
       have q263 := Oom.fuse_neg _ _ _ _ _ _ q262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q259
       have q264 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dH) (Oom.dot (Int.ofNat 1) q191 Oom.dotZ)))) _ q189 q263
       have q265 := Oom.fuse_cancel _ _ _ _ _ _ q200 (Oom.L c.dH) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
       have q267 := Oom.fuse_pos _ _ _ _ _ _ q266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q264)
       have q268 := Oom.fuse_left _ _ _ _ _ _ q181 (Oom.L c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q269 := Oom.fuse_cancel _ _ _ _ _ _ q268 (Oom.L (Nat.clog 2 (2 ^ c.dH)) :) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
       have q271 := Oom.fuse_neg _ _ _ _ _ _ q270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q267
       have q272 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 ^ c.dH))) (Oom.dot (Int.ofNat 1) (Oom.L c.dH) Oom.dotZ))) :) _ q188 q271
       have q273 := Oom.fuse_cancel _ _ _ _ _ _ q200 (Oom.L (Nat.clog 2 (2 ^ c.dH)) :) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q275 := Oom.fuse_pos _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q272)
       have q276 := Oom.fuse_left _ _ _ _ _ _ q181 (Oom.L (Nat.clog 2 (2 ^ c.dH)) :) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q277 := Oom.fuse_cancel _ _ _ _ _ _ q276 (Oom.L (Nat.clog 2 c.H)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q278 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
       have q279 := Oom.fuse_neg _ _ _ _ _ _ q278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q275
       have q280 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.H)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (2 ^ c.dH))) Oom.dotZ))) :) _ q187 q279
       have q281 := Oom.fuse_cancel _ _ _ _ _ _ q200 (Oom.L (Nat.clog 2 c.H)) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
       have q283 := Oom.fuse_pos _ _ _ _ _ _ q282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q280)
       have q284 := Oom.fuse_left _ _ _ _ _ _ q181 (Oom.L (Nat.clog 2 c.H)) (Int.ofNat 1) (Int.ofNat 1) rfl
       let q285 := Oom.L (Nat.clog 2 (c.H / c.p ^ 20))
       have q286 := Oom.fuse_cancel _ _ _ _ _ _ q284 q285 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
       have q288 := Oom.fuse_neg _ _ _ _ _ _ q287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q283
       let q289 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.H)) Oom.dotZ
       have q290 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q285 q289))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.div _ _)) q288
       have q291 := Oom.fuse_cancel _ _ _ _ _ _ q200 q285 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
       have q293 := Oom.fuse_pos _ _ _ _ _ _ q292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q290)
       have q294 := Oom.fuse_left _ _ _ _ _ _ q181 q285 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q295 := Oom.fuse_cancel _ _ _ _ _ _ q294 (Oom.L (Nat.clog 2 c.q)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
       have q297 := Oom.fuse_neg _ _ _ _ _ _ q296 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q293
       have q298 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.q)) (Oom.dot (Int.ofNat 1) q285 Oom.dotZ)))) _ q186 q297
       have q299 := Oom.fuse_cancel _ _ _ _ _ _ q200 (Oom.L (Nat.clog 2 c.q)) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
       have q301 := Oom.fuse_pos _ _ _ _ _ _ q300 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q298)
       have q302 := Oom.fuse_left _ _ _ _ _ _ q181 (Oom.L (Nat.clog 2 c.q)) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q303 := Oom.fuse_cancel _ _ _ _ _ _ q302 q182 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q304 := Oom.fuse_both _ _ _ _ _ _ q303 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
       have q305 := Oom.fuse_neg _ _ _ _ _ _ q304 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q301
       have q306 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q182 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.q)) Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.div _ _)) q305
       have q307 := Oom.fuse_cancel _ _ _ _ _ _ q200 q182 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
       have q309 := Oom.fuse_pos _ _ _ _ _ _ q308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q306)
       have q310 := Oom.fuse_neg _ _ _ _ _ _ q185 rfl rfl rfl false false q309
       have q311 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (Nat.card I))) (Oom.dot (Int.ofNat 1) q182 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
         (@Oom.Push.cLog _ _ hi)) q310
       have q312 := Oom.fuse_pos _ _ _ _ _ _ q171 rfl rfl rfl true _ q180 (Oom.FM.Forward.toHolds _ _ q311)
       have q313 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L (Nat.clog 2 (Nat.card I))) (Int.ofNat 1) (Int.ofNat 1) rfl
       let q314 := Oom.L (Nat.clog 2 (Nat.card I) + q166)
       have q315 := Oom.fuse_cancel _ _ _ _ _ _ q313 q314 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q316 := Oom.fuse_both _ _ _ _ _ _ q315 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q317 := Oom.fuse_neg _ _ _ _ _ _ q316 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q312
       have q318 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two (probe c)))
       have q319 := Oom.eq_le (probe c) _ (@Eq.refl ℕ (c.p ^ shield 256 :))
       have q320 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 256 :)) _ (shield_eq 256) (@Eq.refl Bool true)
       have q321 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 256)
       have q322 := Oom.fuse_right _ _ _ _ _ _ q321 q8 (Int.ofNat 256) (Int.negSucc 0) rfl
       let q323 := Oom.L c.p
       have q324 := Oom.fuse_left _ _ _ _ _ _ q322 q323 (Int.ofNat 256) (Int.ofNat 1) rfl
       let q325 := Oom.L (c.p ^ shield 256)
       have q326 := Oom.fuse_cancel _ _ _ _ _ _ q324 q325 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q327 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q328 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
       have q329 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q330 := Oom.fuse_left _ _ _ _ _ _ q329 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q331 := Oom.fuse_cancel _ _ _ _ _ _ q330 q323 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q333 := Oom.fuse_cancel _ _ _ _ _ _ q16 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q334 := Oom.fuse_cancel _ _ _ _ _ _ q333 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q335 := Oom.fuse_both _ _ _ _ _ _ q334 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q336 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
       have q337 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q8 Oom.dotZ)) :) q336
       have q338 := Oom.fuse_pos _ _ _ _ _ _ q335 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q337
       have q339 := Oom.fuse_neg _ _ _ _ _ _ q332 rfl rfl rfl false false q338
       have q340 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q323 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _ q328 q339
       have q341 := Oom.fuse_cancel _ _ _ _ _ _ q333 q323 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q342 := Oom.fuse_both _ _ _ _ _ _ q341 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q343 := Oom.fuse_pos _ _ _ _ _ _ q342 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q340)
       have q344 := Oom.fuse_neg _ _ _ _ _ _ q327 rfl rfl rfl false false q343
       have q345 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 256) (Int.ofNat 1)
       have q346 := Oom.fuse_right _ _ _ _ _ _ q345 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 255999999999999999999999999999999999999) rfl
       have q347 := Oom.fuse_cancel _ _ _ _ _ _ q346 q8 (Int.negSucc 255) (Int.ofNat 1) rfl
       have q348 := Oom.fuse_both _ _ _ _ _ _ q347 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q349 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 256000000000000000000000000000000000000) (Int.ofNat 256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q350 := Oom.fuse_cancel _ _ _ _ _ _ q349 (Oom.V c.dS) (Int.negSucc 255999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q351 := @Eq.refl ℤ (Int.negSucc 256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q352 := Oom.fuse_both _ _ _ _ _ _ q350 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q351
       have q353 := Oom.fuse_pos _ _ _ _ _ _ q352 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q107
       have q354 := Oom.fuse_pos _ _ _ _ _ _ q348 rfl rfl rfl true _ q353 q149
       have q355 := Oom.fuse_cancel _ _ _ _ _ _ q9 q325 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q356 := Oom.fuse_both _ _ _ _ _ _ q355 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q357 := Oom.fuse_neg _ _ _ _ _ _ q356 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q354
       have q358 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q325 (Oom.dot (Int.ofNat 256) q323 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
         (Int.negSucc 0) q325 Oom.dotZ))) _ q320 q344 q357
       have q359 := Oom.fuse_cancel _ _ _ _ _ _ q17 q325 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q360 := Oom.fuse_both _ _ _ _ _ _ q359 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q361 := Oom.fuse_pos _ _ _ _ _ _ q360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q358)
       have q362 := Oom.fuse_left _ _ _ _ _ _ q9 q325 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 (Oom.L (probe c)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q365 := Oom.fuse_neg _ _ _ _ _ _ q364 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q361
       have q366 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (probe c)) (Oom.dot (Int.ofNat 1) q325 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q319) q365
       have q367 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.L (probe c)) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q368 := Oom.fuse_both _ _ _ _ _ _ q367 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q369 := Oom.fuse_pos _ _ _ _ _ _ q368 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q366)
       have q370 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L (probe c)) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q371 := Oom.fuse_cancel _ _ _ _ _ _ q370 (Oom.L q166) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q372 := Oom.fuse_both _ _ _ _ _ _ q371 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q373 := Oom.fuse_neg _ _ _ _ _ _ q372 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q369
       have q374 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q166) (Oom.dot (Int.ofNat 1) (Oom.L (probe c)) Oom.dotZ)))) _ q318 q373
       have q375 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.L q166) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q376 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q377 := Oom.fuse_pos _ _ _ _ _ _ q376 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q374)
       have q378 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L q166) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q379 := Oom.fuse_cancel _ _ _ _ _ _ q378 q314 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q380 := Oom.fuse_both _ _ _ _ _ _ q379 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q381 := Oom.fuse_neg _ _ _ _ _ _ q380 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q377
       have q382 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q314 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (Nat.card I))) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
         (Oom.dot (Int.negSucc 0) q314 (Oom.dot (Int.ofNat 1) (Oom.L q166) Oom.dotZ)))) _ (And.left q167) q317 q381
       have q383 := Oom.fuse_cancel _ _ _ _ _ _ q17 q314 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q384 := Oom.fuse_both _ _ _ _ _ _ q383 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
       have q385 := Oom.fuse_pos _ _ _ _ _ _ q384 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q382)
       have q386 := Oom.fuse_left _ _ _ _ _ _ q9 q314 (Int.ofNat 1) (Int.ofNat 1) rfl
       let q387 := Oom.L q20
       have q388 := Oom.fuse_cancel _ _ _ _ _ _ q386 q387 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q389 := Oom.fuse_both _ _ _ _ _ _ q388 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q390 := Oom.fuse_neg _ _ _ _ _ _ q389 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q385
       have q391 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q387 (Oom.dot (Int.ofNat 1) q314 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q20 _ (@Oom.C.mul _ q2)) q390
       have q392 := Oom.fuse_cancel _ _ _ _ _ _ q17 q387 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
       have q394 := Oom.fuse_pos _ _ _ _ _ _ q393 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q391)
       have q395 := Oom.fuse_left _ _ _ _ _ _ q9 q387 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q396 := Oom.fuse_cancel _ _ _ _ _ _ q395 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q397 := Oom.fuse_both _ _ _ _ _ _ q396 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q398 := Oom.fuse_neg _ _ _ _ _ _ q397 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q394
       have q399 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q162 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
         (Int.negSucc 0) q162 (Oom.dot (Int.ofNat 1) q387 Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q21)) q165 q398
       have q400 := Oom.fuse_cancel _ _ _ _ _ _ q17 q162 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q401 := Oom.fuse_both _ _ _ _ _ _ q400 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
       have q402 := Oom.fuse_pos _ _ _ _ _ _ q401 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q399)
       have q403 := Oom.fuse_left _ _ _ _ _ _ q9 q162 (Int.ofNat 1) (Int.ofNat 1) rfl
       let q404 := Oom.L (q21 + 1)
       have q405 := Oom.fuse_cancel _ _ _ _ _ _ q403 q404 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q406 := Oom.fuse_both _ _ _ _ _ _ q405 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q407 := Oom.fuse_neg _ _ _ _ _ _ q406 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q402
       have q408 := Oom.fuse_left _ _ _ _ _ _ q16 q8 (Int.negSucc 255) (Int.negSucc 255) rfl
       have q409 := Oom.fuse_cancel _ _ _ _ _ _ q408 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q410 := Oom.fuse_both _ _ _ _ _ _ q409 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q411 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
       have q412 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q411
       have q413 := Oom.fuse_pos _ _ _ _ _ _ q410 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q354 q412
       have q414 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q415 := Oom.fuse_cancel _ _ _ _ _ _ q414 q404 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q417 := Oom.fuse_neg _ _ _ _ _ _ q416 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q413
       have q418 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q404 (Oom.dot (Int.ofNat 1) q162 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q404
         (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q22 q407 q417
       have q419 := Oom.fuse_cancel _ _ _ _ _ _ q17 q404 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
       have q421 := Oom.fuse_pos _ _ _ _ _ _ q420 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q418)
       have q422 := Oom.fuse_left _ _ _ _ _ _ q9 q404 (Int.ofNat 1) (Int.ofNat 1) rfl
       let q423 := Oom.L q10
       have q424 := Oom.fuse_cancel _ _ _ _ _ _ q422 q423 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q425 := Oom.fuse_both _ _ _ _ _ _ q424 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
       have q426 := Oom.fuse_neg _ _ _ _ _ _ q425 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q421
       have q427 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q423 (Oom.dot (Int.ofNat 1) q404 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q10 _ (@Oom.C.add _ _)) q426
       have q428 := Oom.fuse_cancel _ _ _ _ _ _ q17 q423 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q429 := Oom.fuse_both _ _ _ _ _ _ q428 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
       have q430 := Oom.fuse_pos _ _ _ _ _ _ q429 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q427)
       have q431 := Oom.fuse_left _ _ _ _ _ _ q9 q423 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q432 := Oom.fuse_cancel _ _ _ _ _ _ q431 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q433 := Oom.fuse_both _ _ _ _ _ _ q432 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
       have q434 := Oom.fuse_neg _ _ _ _ _ _ q433 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q430
       have q435 := Oom.fuse_right _ _ _ _ _ _ q16 (Oom.V c.dS) (Int.ofNat 2) (Int.ofNat 2) rfl
       have q436 := Oom.fuse_both _ _ _ _ _ _ q435 q8 (Int.negSucc 255) (Int.ofNat 32) (Int.negSucc 223) rfl
       let q437 := Oom.L q11
       have q438 := Oom.fuse_cancel _ _ _ _ _ _ q436 q437 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q439 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.negSucc 1) (Int.ofNat 9) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
       have q440 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 224) (Int.ofNat 1)
       have q441 := Oom.fuse_both _ _ _ _ _ _ q440 (Oom.V c.dS) (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 223999999999999999999999999999999999997) rfl
       have q442 := Oom.fuse_cancel _ _ _ _ _ _ q441 q8 (Int.negSucc 223) (Int.ofNat 1) rfl
       have q443 := Oom.fuse_both _ _ _ _ _ _ q442 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
       have q444 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 223999999999999999999999999999999999998) (Int.ofNat 223999999999999999999999999999999999997999999999999999999999999999999999999999999999999999999999999999999999993)
       have q445 := Oom.fuse_cancel _ _ _ _ _ _ q444 (Oom.V c.dS) (Int.negSucc 223999999999999999999999999999999999997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q446 := @Eq.refl ℤ (Int.negSucc 223999999999999999999999999999999999997999999999999999999999999999999999999999999999999999999999999999999999992)
       have q447 := Oom.fuse_both _ _ _ _ _ _ q445 Oom.dotU (Int.ofNat 7) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q446
       have q448 := Oom.fuse_pos _ _ _ _ _ _ q447 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q107
       have q449 := Oom.fuse_pos _ _ _ _ _ _ q443 rfl rfl rfl true _ q448 q149
       have q450 := @Nat.card_fun _ (Fin q4) (@instFiniteOption _ qi1)
       have q451 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ q450))
       have q452 := Oom.fuse_right _ _ _ _ _ _ q181 q8 (Int.ofNat 32) (Int.negSucc 31) rfl
       let q453 := Nat.card (Option K)
       let q454 := Oom.L (Nat.clog 2 (Nat.card (Fin q4) ^ q453))
       have q455 := Oom.fuse_left _ _ _ _ _ _ q452 q454 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q456 := Oom.fuse_cancel _ _ _ _ _ _ q455 q437 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q457 := Oom.fuse_both _ _ _ _ _ _ q456 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
       let q459 := Nat.clog 2 (Nat.card (Fin q4))
       let q460 := Oom.L (q459 * q453)
       let q461 := Oom.L q459
       have q464 := fun (q458 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q460 (Oom.dot (Int.ofNat 1) (Oom.L q453) (Oom.dot (Int.ofNat 1) q461 Oom.dotZ))))) (q462 : Oom.Miss false (Oom.dot
         (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q460 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q459 q453 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q460 _ _ _ (@Oom.Order.step _ _ q461 _ _ _ rfl) rfl) q458) q462
       have q465 := Oom.fuse_left _ _ _ _ _ _ q452 q461 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q466 := Oom.fuse_left _ _ _ _ _ _ q465 (Oom.L q453) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q467 := Oom.fuse_cancel _ _ _ _ _ _ q466 q460 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q468 := Oom.fuse_both _ _ _ _ _ _ q467 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
       have q469 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V c.dS) (Int.negSucc 1) (Int.negSucc 1) rfl
       have q470 := Oom.fuse_cancel _ _ _ _ _ _ q469 q8 (Int.negSucc 31) (Int.ofNat 32) rfl
       have q471 := Oom.fuse_left _ _ _ _ _ _ q470 q461 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q472 := Oom.fuse_cancel _ _ _ _ _ _ q471 (Oom.L q453) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q473 := Oom.fuse_both _ _ _ _ _ _ q472 Oom.dotU (Int.negSucc 8) (Int.ofNat 1) (Int.negSucc 7) rfl
       have q474 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Nat.card_fin q4))
       let q475 := max (Nat.clog 2 (rad c)) (Nat.clog 2 1)
       have q476 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q475 + 1)))
       have q477 := Oom.Push.cLog _ _ (Oom.eq_le (rad c) _ (@Eq.refl ℕ (c.H ^ 8 :)))
       let q479 := Oom.L (Nat.clog 2 c.H * 8)
       have q481 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 c.H * 8))
       have q483 := fun (q478 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q479 (Oom.dot (Int.ofNat 1) (Oom.L 8) q289)))) (q480 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
         (Int.negSucc 0) q479 Oom.dotZ))) => And.left q481 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q479 _ _ _ (@Oom.Order.step _ _ _ _ _ q289 rfl) rfl) q478) q480
       have q484 := Oom.fuse_left _ _ _ _ _ _ q469 (Oom.L (Nat.clog 2 c.H)) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q485 := Oom.fuse_cancel _ _ _ _ _ _ q484 (Oom.L 8) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q486 := Oom.fuse_both _ _ _ _ _ _ q485 Oom.dotU (Int.negSucc 6) (Int.ofNat 3) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
       have q487 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 8) 3 (@Eq.refl Bool true)
       have q488 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 8) Oom.dotZ)) q487
       have q489 := Oom.fuse_pos _ _ _ _ _ _ q486 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q283 q488
       have q490 := Oom.fuse_left _ _ _ _ _ _ q284 (Oom.L 8) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q491 := Oom.fuse_cancel _ _ _ _ _ _ q490 q479 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q492 := Oom.fuse_both _ _ _ _ _ _ q491 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
       have q493 := Oom.fuse_neg _ _ _ _ _ _ q492 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q489
       have q494 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000004)
       have q495 := Oom.fuse_cancel _ _ _ _ _ _ q494 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q496 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000003)
       have q497 := Oom.fuse_both _ _ _ _ _ _ q495 Oom.dotU (Int.negSucc 3) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q496
       have q498 := Oom.fuse_pos _ _ _ _ _ _ q497 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q107
       have q499 := Oom.fuse_cancel _ _ _ _ _ _ q207 q479 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q500 := Oom.fuse_both _ _ _ _ _ _ q499 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 3) rfl
       have q501 := Oom.fuse_neg _ _ _ _ _ _ q500 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q498
       have q502 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q483 q493 q501)
       have q503 := Oom.fuse_cancel _ _ _ _ _ _ q200 q479 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q504 := Oom.fuse_both _ _ _ _ _ _ q503 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
       have q505 := Oom.fuse_pos _ _ _ _ _ _ q504 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q502
       have q506 := Oom.fuse_left _ _ _ _ _ _ q181 q479 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q507 := Oom.fuse_cancel _ _ _ _ _ _ q506 (Oom.L (Nat.clog 2 (c.H ^ 8)) :) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q508 := Oom.fuse_both _ _ _ _ _ _ q507 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
       have q509 := Oom.fuse_neg _ _ _ _ _ _ q508 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q505
       have q510 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (c.H ^ 8))) (Oom.dot (Int.ofNat 1) q479 Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (Oom.C.pow c.H 8)) q509
       have q511 := Oom.fuse_cancel _ _ _ _ _ _ q200 (Oom.L (Nat.clog 2 (c.H ^ 8)) :) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q512 := Oom.fuse_both _ _ _ _ _ _ q511 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q513 := Oom.fuse_pos _ _ _ _ _ _ q512 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q510)
       have q514 := Oom.fuse_left _ _ _ _ _ _ q181 (Oom.L (Nat.clog 2 (c.H ^ 8)) :) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q515 := Oom.fuse_cancel _ _ _ _ _ _ q514 (Oom.L (Nat.clog 2 (rad c))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q516 := Oom.fuse_both _ _ _ _ _ _ q515 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
       have q517 := Oom.fuse_neg _ _ _ _ _ _ q516 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q513
       have q518 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (rad c))) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (c.H ^ 8))) Oom.dotZ))) :) _
         (Oom.Laws.L_leRow _ _ q477) q517
       have q519 := Oom.fuse_cancel _ _ _ _ _ _ q200 (Oom.L (Nat.clog 2 (rad c))) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q520 := Oom.fuse_both _ _ _ _ _ _ q519 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
       have q521 := Oom.fuse_pos _ _ _ _ _ _ q520 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q518)
       have q522 := Oom.fuse_left _ _ _ _ _ _ q181 (Oom.L (Nat.clog 2 (rad c))) (Int.ofNat 1) (Int.ofNat 1) rfl
       let q523 := Oom.L q475
       have q524 := Oom.fuse_cancel _ _ _ _ _ _ q522 q523 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q525 := Oom.fuse_both _ _ _ _ _ _ q524 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
       have q526 := Oom.fuse_neg _ _ _ _ _ _ q525 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q521
       have q527 := Oom.fuse_left _ _ _ _ _ _ q23 (Oom.V c.dS) (Int.negSucc 1) (Int.negSucc 0) rfl
       have q528 := Oom.fuse_cancel _ _ _ _ _ _ q527 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q529 := Oom.fuse_both _ _ _ _ _ _ q528 Oom.dotU (Int.negSucc 6) (Int.negSucc 0) (Int.negSucc 3) rfl
       have q530 := Oom.fuse_pos _ _ _ _ _ _ q529 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q498 (Oom.FM.Forward.toHolds _ _ q159)
       have q531 := Oom.fuse_left _ _ _ _ _ _ q181 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q532 := Oom.fuse_cancel _ _ _ _ _ _ q531 q523 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q533 := Oom.fuse_both _ _ _ _ _ _ q532 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
       have q534 := Oom.fuse_neg _ _ _ _ _ _ q533 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q530
       have q535 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q523 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (rad c))) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
         (Int.negSucc 0) q523 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q475)) q526 q534
       have q536 := Oom.fuse_cancel _ _ _ _ _ _ q200 q523 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q537 := Oom.fuse_both _ _ _ _ _ _ q536 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
       have q538 := Oom.fuse_pos _ _ _ _ _ _ q537 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q535)
       have q539 := Oom.fuse_left _ _ _ _ _ _ q181 q523 (Int.ofNat 1) (Int.ofNat 1) rfl
       let q540 := Oom.L (q475 + 1)
       have q541 := Oom.fuse_cancel _ _ _ _ _ _ q539 q540 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q542 := Oom.fuse_both _ _ _ _ _ _ q541 Oom.dotU (Int.ofNat 1) (Int.ofNat 8) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
       have q543 := Oom.fuse_neg _ _ _ _ _ _ q542 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q538
       have q544 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000007)
       have q545 := Oom.fuse_cancel _ _ _ _ _ _ q544 (Oom.V c.dS) (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q546 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000006)
       have q547 := Oom.fuse_both _ _ _ _ _ _ q545 Oom.dotU (Int.negSucc 6) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q546
       have q548 := Oom.fuse_pos _ _ _ _ _ _ q547 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q107
       have q549 := Oom.fuse_cancel _ _ _ _ _ _ q469 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q550 := Oom.fuse_both _ _ _ _ _ _ q549 Oom.dotU (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 6) rfl
       have q551 := Oom.fuse_pos _ _ _ _ _ _ q550 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q548 q412
       have q552 := Oom.fuse_left _ _ _ _ _ _ q181 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q553 := Oom.fuse_cancel _ _ _ _ _ _ q552 q540 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q554 := Oom.fuse_both _ _ _ _ _ _ q553 Oom.dotU (Int.ofNat 1) (Int.ofNat 8) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
       have q555 := Oom.fuse_neg _ _ _ _ _ _ q554 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q551
       have q556 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q540 (Oom.dot (Int.ofNat 1) q523 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q540
         (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q476 q543 q555
       have q557 := Oom.fuse_cancel _ _ _ _ _ _ q200 q540 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q558 := Oom.fuse_both _ _ _ _ _ _ q557 Oom.dotU (Int.negSucc 7) (Int.ofNat 8) (Int.ofNat 0) rfl
       have q559 := Oom.fuse_pos _ _ _ _ _ _ q558 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q556)
       have q560 := Oom.fuse_left _ _ _ _ _ _ q181 q540 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q561 := Oom.fuse_cancel _ _ _ _ _ _ q560 (Oom.L (Nat.clog 2 q4)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q562 := Oom.fuse_both _ _ _ _ _ _ q561 Oom.dotU (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 7) (@Eq.refl ℤ (Int.negSucc 7))
       have q563 := Oom.fuse_neg _ _ _ _ _ _ q562 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q559
       have q564 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q4)) (Oom.dot (Int.ofNat 1) q540 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q563
       have q565 := Oom.fuse_cancel _ _ _ _ _ _ q200 (Oom.L (Nat.clog 2 q4)) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q566 := Oom.fuse_both _ _ _ _ _ _ q565 Oom.dotU (Int.negSucc 7) (Int.ofNat 8) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q567 := Oom.fuse_pos _ _ _ _ _ _ q566 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q564)
       have q568 := Oom.fuse_left _ _ _ _ _ _ q181 (Oom.L (Nat.clog 2 q4)) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q569 := Oom.fuse_cancel _ _ _ _ _ _ q568 q461 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q570 := Oom.fuse_both _ _ _ _ _ _ q569 Oom.dotU (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 7) (@Eq.refl ℤ (Int.negSucc 7))
       have q571 := Oom.fuse_neg _ _ _ _ _ _ q570 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q567
       have q572 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q461 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q4)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q474) q571
       have q573 := Oom.fuse_cancel _ _ _ _ _ _ q200 q461 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q574 := Oom.fuse_both _ _ _ _ _ _ q573 Oom.dotU (Int.negSucc 7) (Int.ofNat 8) (Int.ofNat 0) rfl
       have q575 := Oom.fuse_pos _ _ _ _ _ _ q574 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q572)
       have q576 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Finite.card_option _ qi1))
       have q577 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.ofNat 32) (Int.negSucc 31) rfl
       let q578 := Oom.L (Nat.card K + 1)
       have q579 := Oom.fuse_left _ _ _ _ _ _ q577 q578 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q580 := Oom.fuse_cancel _ _ _ _ _ _ q579 (Oom.L q453) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q581 := Oom.fuse_both _ _ _ _ _ _ q580 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q582 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.card K + 1))
       have q583 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 32 :)) _ (shield_eq 32) (@Eq.refl Bool true)
       have q584 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 32)
       have q585 := Oom.fuse_right _ _ _ _ _ _ q584 q8 (Int.ofNat 32) (Int.negSucc 0) rfl
       have q586 := Oom.fuse_left _ _ _ _ _ _ q585 q323 (Int.ofNat 32) (Int.ofNat 1) rfl
       let q587 := Oom.L (c.p ^ shield 32)
       have q588 := Oom.fuse_cancel _ _ _ _ _ _ q586 q587 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q589 := Oom.fuse_both _ _ _ _ _ _ q588 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q590 := Oom.fuse_neg _ _ _ _ _ _ q589 rfl rfl rfl false false q343
       have q591 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 32) (Int.ofNat 1)
       have q592 := Oom.fuse_right _ _ _ _ _ _ q591 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 31999999999999999999999999999999999999) rfl
       have q593 := Oom.fuse_cancel _ _ _ _ _ _ q592 q8 (Int.negSucc 31) (Int.ofNat 1) rfl
       have q594 := Oom.fuse_both _ _ _ _ _ _ q593 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q595 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 32000000000000000000000000000000000000) (Int.ofNat 32000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q596 := Oom.fuse_cancel _ _ _ _ _ _ q595 (Oom.V c.dS) (Int.negSucc 31999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q597 := @Eq.refl ℤ (Int.negSucc 32000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q598 := Oom.fuse_both _ _ _ _ _ _ q596 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q597
       have q599 := Oom.fuse_pos _ _ _ _ _ _ q598 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q107
       have q600 := Oom.fuse_pos _ _ _ _ _ _ q594 rfl rfl rfl true _ q599 q149
       have q601 := Oom.fuse_cancel _ _ _ _ _ _ q577 q587 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q602 := Oom.fuse_both _ _ _ _ _ _ q601 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q603 := Oom.fuse_neg _ _ _ _ _ _ q602 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q600
       have q604 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q587 (Oom.dot (Int.ofNat 32) q323 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
         (Int.negSucc 0) q587 Oom.dotZ))) _ q583 q590 q603
       have q605 := Oom.fuse_cancel _ _ _ _ _ _ q16 q8 (Int.negSucc 31) (Int.ofNat 32) rfl
       have q606 := Oom.fuse_cancel _ _ _ _ _ _ q605 q587 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q607 := Oom.fuse_both _ _ _ _ _ _ q606 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q608 := Oom.fuse_pos _ _ _ _ _ _ q607 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q604)
       have q609 := Oom.fuse_left _ _ _ _ _ _ q577 q587 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q610 := Oom.fuse_cancel _ _ _ _ _ _ q609 (Oom.L (Nat.card K)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q611 := Oom.fuse_both _ _ _ _ _ _ q610 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q612 := Oom.fuse_neg _ _ _ _ _ _ q611 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q608
       have q613 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card K)) (Oom.dot (Int.ofNat 1) q587 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ hk) q612
       have q614 := Oom.fuse_cancel _ _ _ _ _ _ q605 (Oom.L (Nat.card K)) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q615 := Oom.fuse_both _ _ _ _ _ _ q614 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q616 := Oom.fuse_pos _ _ _ _ _ _ q615 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q613)
       have q617 := Oom.fuse_left _ _ _ _ _ _ q577 (Oom.L (Nat.card K)) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q618 := Oom.fuse_cancel _ _ _ _ _ _ q617 q578 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q619 := Oom.fuse_both _ _ _ _ _ _ q618 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q620 := Oom.fuse_neg _ _ _ _ _ _ q619 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q616
       have q621 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 32)
       have q622 := Oom.fuse_left _ _ _ _ _ _ q621 q8 (Int.negSucc 31) (Int.negSucc 0) rfl
       have q623 := Oom.fuse_cancel _ _ _ _ _ _ q622 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q624 := Oom.fuse_both _ _ _ _ _ _ q623 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q625 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000)
       have q626 := Oom.fuse_right _ _ _ _ _ _ q625 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
       have q627 := Oom.fuse_cancel _ _ _ _ _ _ q626 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q628 := Oom.fuse_both _ _ _ _ _ _ q627 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q629 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
       have q630 := Oom.fuse_cancel _ _ _ _ _ _ q629 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q631 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
       have q632 := Oom.fuse_both _ _ _ _ _ _ q630 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q631
       have q633 := Oom.fuse_pos _ _ _ _ _ _ q632 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q107
       have q634 := Oom.fuse_pos _ _ _ _ _ _ q628 rfl rfl rfl true _ q633 q149
       have q635 := Oom.fuse_pos _ _ _ _ _ _ q624 rfl rfl rfl true _ q634 q412
       have q636 := Oom.fuse_left _ _ _ _ _ _ q577 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q637 := Oom.fuse_cancel _ _ _ _ _ _ q636 q578 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q638 := Oom.fuse_both _ _ _ _ _ _ q637 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q639 := Oom.fuse_neg _ _ _ _ _ _ q638 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q635
       have q640 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q578 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card K)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
         (Int.negSucc 0) q578 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (And.left q582) q620 q639
       have q641 := Oom.fuse_cancel _ _ _ _ _ _ q605 q578 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q642 := Oom.fuse_both _ _ _ _ _ _ q641 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
       have q643 := Oom.fuse_pos _ _ _ _ _ _ q642 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q640)
       have q644 := Oom.fuse_neg _ _ _ _ _ _ q581 rfl rfl rfl false false q643
       have q645 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q453) (Oom.dot (Int.ofNat 1) q578 Oom.dotZ)))) _ q576 q644
       have q646 := Oom.fuse_pos _ _ _ _ _ _ q473 rfl rfl rfl true _ q575 (Oom.FM.Forward.toHolds _ _ q645)
       have q647 := Oom.fuse_neg _ _ _ _ _ _ q468 rfl rfl rfl false false q646
       have q648 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 16) (Int.ofNat 1)
       have q649 := Oom.fuse_both _ _ _ _ _ _ q648 (Oom.V c.dS) (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 16000000000000000000000000000000000000) rfl
       have q650 := Oom.fuse_cancel _ _ _ _ _ _ q649 q8 (Int.negSucc 15) (Int.ofNat 1) rfl
       have q651 := Oom.fuse_both _ _ _ _ _ _ q650 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
       have q652 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 16000000000000000000000000000000000001) (Int.ofNat 16000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000005)
       have q653 := Oom.fuse_cancel _ _ _ _ _ _ q652 (Oom.V c.dS) (Int.negSucc 16000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q654 := @Eq.refl ℤ (Int.negSucc 16000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000004)
       have q655 := Oom.fuse_both _ _ _ _ _ _ q653 Oom.dotU (Int.negSucc 4) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q654
       have q656 := Oom.fuse_pos _ _ _ _ _ _ q655 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q107
       have q657 := Oom.fuse_pos _ _ _ _ _ _ q651 rfl rfl rfl true _ q656 q149
       have q658 := Oom.fuse_right _ _ _ _ _ _ q207 q8 (Int.ofNat 32) (Int.negSucc 15) rfl
       have q659 := Oom.fuse_cancel _ _ _ _ _ _ q658 q460 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q660 := Oom.fuse_both _ _ _ _ _ _ q659 Oom.dotU (Int.negSucc 0) (Int.ofNat 9) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 9))
       have q661 := Oom.fuse_neg _ _ _ _ _ _ q660 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q657
       have q662 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q464 q647 q661)
       have q663 := Oom.fuse_cancel _ _ _ _ _ _ q200 q8 (Int.negSucc 31) (Int.ofNat 32) rfl
       have q664 := Oom.fuse_cancel _ _ _ _ _ _ q663 q460 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q665 := Oom.fuse_both _ _ _ _ _ _ q664 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q666 := Oom.fuse_pos _ _ _ _ _ _ q665 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q662
       have q667 := Oom.fuse_left _ _ _ _ _ _ q452 q460 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q668 := Oom.fuse_cancel _ _ _ _ _ _ q667 q454 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q669 := Oom.fuse_both _ _ _ _ _ _ q668 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) (@Eq.refl ℤ (Int.negSucc 8))
       have q670 := Oom.fuse_neg _ _ _ _ _ _ q669 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q666
       have q671 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q454 (Oom.dot (Int.ofNat 1) q460 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.pow _ q453)) q670
       have q672 := Oom.fuse_cancel _ _ _ _ _ _ q663 q454 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q673 := Oom.fuse_both _ _ _ _ _ _ q672 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q674 := Oom.fuse_pos _ _ _ _ _ _ q673 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q671)
       have q675 := Oom.fuse_neg _ _ _ _ _ _ q457 rfl rfl rfl false false q674
       have q676 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q437 (Oom.dot (Int.ofNat 1) q454 Oom.dotZ)))) _ q451 q675
       have q677 := Oom.fuse_pos _ _ _ _ _ _ q439 rfl rfl rfl true _ q449 (Oom.FM.Forward.toHolds _ _ q676)
       have q678 := Oom.fuse_left _ _ _ _ _ _ q9 q437 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q679 := Oom.fuse_cancel _ _ _ _ _ _ q678 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q680 := Oom.fuse_both _ _ _ _ _ _ q679 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
       have q681 := Oom.fuse_neg _ _ _ _ _ _ q680 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q677
       have q682 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.ofNat 1) q423 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q12
         (Oom.dot (Int.ofNat 1) q437 Oom.dotZ)))) _ (And.left (@Oom.Laws.L_add_up q10 q11 _ rfl)) q434 q681
       have q683 := Oom.fuse_pos _ _ _ _ _ _ q19 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q682)
       have q684 := Oom.fuse_neg _ _ _ _ _ _ q15 rfl rfl rfl false false q683
       have q685 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
       have q686 := Oom.fuse_both _ _ _ _ _ _ q685 q8 (Int.ofNat 256) (Int.negSucc 4095) (Int.negSucc 1279) rfl
       have q687 := Oom.fuse_cancel _ _ _ _ _ _ q686 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q688 := Oom.fuse_both _ _ _ _ _ _ q687 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 1) rfl
       have q689 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1280) (Int.ofNat 1)
       have q690 := Oom.fuse_right _ _ _ _ _ _ q689 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1279999999999999999999999999999999999999) rfl
       have q691 := Oom.fuse_cancel _ _ _ _ _ _ q690 q8 (Int.negSucc 1279) (Int.ofNat 1) rfl
       have q692 := Oom.fuse_both _ _ _ _ _ _ q691 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q693 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1280000000000000000000000000000000000000) (Int.ofNat 1279999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       have q694 := Oom.fuse_cancel _ _ _ _ _ _ q693 (Oom.V c.dS) (Int.negSucc 1279999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q695 := @Eq.refl ℤ (Int.negSucc 1279999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998)
       have q696 := Oom.fuse_both _ _ _ _ _ _ q694 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q695
       have q697 := Oom.fuse_pos _ _ _ _ _ _ q696 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q107
       have q698 := Oom.fuse_pos _ _ _ _ _ _ q692 rfl rfl rfl true _ q697 q149
       have q702 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.negSucc 4095) (Int.ofNat 4096) rfl
       have q703 := Oom.fuse_left _ _ _ _ _ _ q702 (Oom.L (Scale.stateBits c)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q704 := Oom.fuse_cancel _ _ _ _ _ _ q703 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q705 := Oom.fuse_both _ _ _ _ _ _ q704 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       let q707 := Oom.L (c.p ^ shield 4096)
       have q708 := Oom.eq_le _ (Scale.stateBits c) (@Eq.refl ℕ (c.p ^ shield 4096 :))
       have q710 := fun (q706 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Scale.stateBits c)) (Oom.dot (Int.negSucc 0) q707 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q708 (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q707 _ _ _ rfl) q706)
       have q711 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 4096 :)) _ (shield_eq 4096) (@Eq.refl Bool true)
       have q712 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4096)
       have q713 := Oom.fuse_right _ _ _ _ _ _ q712 q8 (Int.negSucc 4095) (Int.ofNat 1) rfl
       have q714 := Oom.fuse_left _ _ _ _ _ _ q713 q323 (Int.negSucc 4095) (Int.negSucc 0) rfl
       have q715 := Oom.fuse_cancel _ _ _ _ _ _ q714 q707 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q716 := Oom.fuse_both _ _ _ _ _ _ q715 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q719 := fun (q717 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q323 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c)))
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q323 _ _ rfl) q717)
       have q720 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q721 := Oom.fuse_left _ _ _ _ _ _ q720 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q722 := Oom.fuse_cancel _ _ _ _ _ _ q721 q323 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q723 := Oom.fuse_both _ _ _ _ _ _ q722 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q724 := Oom.fuse_cancel _ _ _ _ _ _ q16 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q725 := Oom.fuse_cancel _ _ _ _ _ _ q724 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q726 := Oom.fuse_both _ _ _ _ _ _ q725 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q727 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
       have q728 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q8 Oom.dotZ)) :) q727
       have q729 := Oom.fuse_pos _ _ _ _ _ _ q726 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q728
       have q730 := Oom.fuse_neg _ _ _ _ _ _ q723 rfl rfl rfl false false q729
       have q731 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q719 q730)
       have q732 := Oom.fuse_cancel _ _ _ _ _ _ q724 q323 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q733 := Oom.fuse_both _ _ _ _ _ _ q732 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q734 := Oom.fuse_pos _ _ _ _ _ _ q733 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q731
       have q735 := Oom.fuse_neg _ _ _ _ _ _ q716 rfl rfl rfl false false q734
       have q736 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q707 (Oom.dot (Int.negSucc 4095) q323 Oom.dotZ)))) _ q711 q735
       have q737 := Oom.fuse_cancel _ _ _ _ _ _ q16 q8 (Int.ofNat 4096) (Int.negSucc 4095) rfl
       have q738 := Oom.fuse_cancel _ _ _ _ _ _ q737 q707 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q739 := Oom.fuse_both _ _ _ _ _ _ q738 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q740 := Oom.fuse_pos _ _ _ _ _ _ q739 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q736)
       have q741 := Oom.fuse_left _ _ _ _ _ _ q702 q707 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q742 := Oom.fuse_cancel _ _ _ _ _ _ q741 (Oom.L (Scale.stateBits c)) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q743 := Oom.fuse_both _ _ _ _ _ _ q742 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q744 := Oom.fuse_neg _ _ _ _ _ _ q743 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q740
       have q745 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q710 q744)
       have q746 := Oom.fuse_cancel _ _ _ _ _ _ q737 (Oom.L (Scale.stateBits c)) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q747 := Oom.fuse_both _ _ _ _ _ _ q746 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q748 := Oom.fuse_pos _ _ _ _ _ _ q747 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q745
       have q749 := Oom.fuse_neg _ _ _ _ _ _ q705 rfl rfl rfl true true q748
       have q753 := fun (q1 : Nat.lt (Scale.stateBits c) q5) => have q701 := (fun (q699 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) (Oom.L (Scale.stateBits c)) Oom.dotZ)))) => And.left
         (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q6 _ _ rfl) q699) :); have q750 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q701 q749) :);
         have q751 := (Oom.fuse_pos _ _ _ _ _ _ q688 rfl rfl rfl false _ q698 q750 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 1) q12 Oom.dotZ)))) _
                                                                                          (@Oom.Laws.L_leRow q5 _ (@Oom.C.mul q3 _)) q684 q751 :)
       exact Nat.le_of_not_gt q753))
  refine ⟨p, fun ar x ha => ?_⟩
  rw [hp ar x (fun _ => le_rfl) (by (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1 _
                                     have q2 := Oom.Laws.L_leRow _ _ (@Oom.sum_bound I qi1 (fun i => probe c))
                                     have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                     let q4 := Oom.V c.dp
                                     have q5 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 63) (Int.ofNat 64) rfl
                                     have q6 := Oom.fuse_right _ _ _ _ _ _ q5 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                     let q7 := Oom.L (Nat.card I * peak fun (i : I) => probe c)
                                     have q8 := Oom.fuse_left _ _ _ _ _ _ q6 q7 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     let q9 := Oom.L (∑ i : I, probe c)
                                     have q10 := Oom.fuse_cancel _ _ _ _ _ _ q8 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                     have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q4 (Int.ofNat 64) (Int.negSucc 63) rfl
                                     have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                     have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     let q18 := Oom.L (peak fun (i : I) => probe c)
                                     have q20 := @Eq.refl ℕ (Nat.card I * peak fun (i : I) => probe c)
                                     have q22 := fun (q17 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q7 (Oom.dot (Int.ofNat 1) q18 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card I)) Oom.dotZ)))))
                                       (q19 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q7 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ q20) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q7 _ _ _
                                       (@Oom.Order.step _ _ _ q18 _ _ rfl) rfl) q17) q19
                                     have q23 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q24 := Oom.fuse_left _ _ _ _ _ _ q23 q18 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q7 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q27 := Oom.fuse_both _ _ _ _ _ _ q12 q4 (Int.ofNat 64) (Int.ofNat 256) (Int.ofNat 320) rfl
                                     have q28 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.V c.dJ) (Int.negSucc 9) (Int.negSucc 9) rfl
                                     have q29 := Oom.fuse_left _ _ _ _ _ _ q28 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q18 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q32 := Oom.fuse_cancel _ _ _ _ _ _ q12 q4 (Int.ofNat 320) (Int.negSucc 319) rfl
                                     have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                     have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q36 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 319) (Int.ofNat 320) rfl
                                     have q37 := Oom.fuse_right _ _ _ _ _ _ q36 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                     let q38 := Oom.L (c.q / c.p ^ shield 300)
                                     have q39 := Oom.fuse_left _ _ _ _ _ _ q37 q38 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L (Nat.card I)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     let q43 := Oom.L (c.p ^ shield 300)
                                     let q44 := Oom.L c.q
                                     have q47 := fun (q42 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q38 (Oom.dot (Int.negSucc 0) q43 (Oom.dot (Int.ofNat 1) q44 Oom.dotZ))))) (q45 : Oom.Miss false (Oom.dot
                                       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q38 Oom.dotZ))) => And.left (@Oom.Laws.L_div_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q38 _ _ _
                                       (@Oom.Order.step _ _ q44 q43 _ _ rfl) rfl) q42) q45
                                     have q48 := Oom.fuse_left _ _ _ _ _ _ q37 q44 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q49 := Oom.fuse_left _ _ _ _ _ _ q48 q43 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q38 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q52 := Oom.fuse_both _ _ _ _ _ _ q12 q4 (Int.ofNat 320) (Int.negSucc 299) (Int.ofNat 20) rfl
                                     have q53 := Oom.fuse_left _ _ _ _ _ _ q52 (Oom.V c.dJ) (Int.negSucc 9) (Int.negSucc 9) rfl
                                     have q54 := Oom.fuse_left _ _ _ _ _ _ q53 q44 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 q43 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q57 := Oom.fuse_cancel _ _ _ _ _ _ q12 q4 (Int.ofNat 20) (Int.negSucc 19) rfl
                                     have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                     have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 q44 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q61 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.q_eq c))
                                     have q62 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 19) (Int.ofNat 20) rfl
                                     have q63 := Oom.fuse_right _ _ _ _ _ _ q62 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                     let q64 := Oom.L (c.H / c.p ^ 20)
                                     have q65 := Oom.fuse_left _ _ _ _ _ _ q63 q64 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 q44 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     let q69 := Oom.L (c.p ^ 20)
                                     let q71 := Oom.dot (Int.negSucc 0) q64 Oom.dotZ
                                     have q72 := Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.H / c.p ^ 20 :))
                                     have q74 := fun (q68 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q64 (Oom.dot (Int.negSucc 0) q69 (Oom.dot (Int.ofNat 1) (Oom.L c.H) Oom.dotZ))))) (q70 : Oom.Miss false
                                       (Oom.dot (Int.negSucc 0) Oom.dotU q71)) => And.left q72 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q64 _ _ _ (@Oom.Order.step _ _ _ q69 _ _ rfl) rfl) q68) q70
                                     have q75 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q76 := Oom.fuse_left _ _ _ _ _ _ q75 q69 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q64 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q79 := Oom.fuse_left _ _ _ _ _ _ q57 (Oom.V c.dJ) (Int.negSucc 9) (Int.negSucc 9) rfl
                                     have q80 := Oom.fuse_left _ _ _ _ _ _ q79 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 q69 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q83 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.H_eq c))
                                     have q84 := Oom.fuse_right _ _ _ _ _ _ q3 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                     let q85 := Oom.L (2 ^ c.dH)
                                     have q86 := Oom.fuse_left _ _ _ _ _ _ q84 q85 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q87 := Oom.fuse_cancel _ _ _ _ _ _ q86 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q88 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q89 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dH :))
                                     have q90 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
                                     have q91 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                     have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q94 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                     have q95 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) (Oom.dot (Int.ofNat 10) (Oom.V c.dJ) Oom.dotZ))) q94
                                     have q96 := Oom.fuse_pos _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q95
                                     have q97 := Oom.fuse_left _ _ _ _ _ _ q84 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q98 := Oom.fuse_cancel _ _ _ _ _ _ q97 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q100 := Oom.fuse_neg _ _ _ _ _ _ q99 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q96
                                     have q101 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V c.dH) (Oom.dot (Int.ofNat 1) (Oom.V (10 * c.dJ)) Oom.dotZ)))) _ q90 q100
                                     have q102 := Oom.fuse_cancel _ _ _ _ _ _ q91 (Oom.V c.dH) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q104 := Oom.fuse_pos _ _ _ _ _ _ q103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q101)
                                     have q105 := Oom.fuse_left _ _ _ _ _ _ q84 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q106 := Oom.fuse_cancel _ _ _ _ _ _ q105 q85 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q107 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q108 := Oom.fuse_neg _ _ _ _ _ _ q107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q104
                                     have q109 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q85 (Oom.dot (Int.ofNat 1) (Oom.V c.dH) Oom.dotZ)))) _ q89 q108
                                     have q110 := Oom.fuse_cancel _ _ _ _ _ _ q91 q85 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q112 := Oom.fuse_pos _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q109)
                                     have q113 := Oom.fuse_neg _ _ _ _ _ _ q88 rfl rfl rfl false false q112
                                     have q114 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.H) (Oom.dot (Int.ofNat 1) q85 Oom.dotZ)))) _ q83 q113
                                     have q115 := Oom.fuse_cancel _ _ _ _ _ _ q91 (Oom.L c.H) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q117 := Oom.fuse_pos _ _ _ _ _ _ q116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q114)
                                     have q118 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ 20 :)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                     have q119 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20)
                                     have q120 := Oom.fuse_right _ _ _ _ _ _ q119 q4 (Int.negSucc 19) (Int.ofNat 1) rfl
                                     let q121 := Oom.L c.p
                                     have q122 := Oom.fuse_left _ _ _ _ _ _ q120 q121 (Int.negSucc 19) (Int.negSucc 0) rfl
                                     have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 q69 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q127 := fun (q125 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q121 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                       (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q121 _ _ rfl) q125)
                                     have q128 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q129 := Oom.fuse_left _ _ _ _ _ _ q128 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q130 := Oom.fuse_cancel _ _ _ _ _ _ q129 q121 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q132 := Oom.fuse_cancel _ _ _ _ _ _ q12 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q133 := Oom.fuse_cancel _ _ _ _ _ _ q132 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q135 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                     have q136 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q4 Oom.dotZ)) :) q135
                                     have q137 := Oom.fuse_pos _ _ _ _ _ _ q134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q136
                                     have q138 := Oom.fuse_neg _ _ _ _ _ _ q131 rfl rfl rfl false false q137
                                     have q139 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q127 q138)
                                     have q140 := Oom.fuse_cancel _ _ _ _ _ _ q132 q121 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q142 := Oom.fuse_pos _ _ _ _ _ _ q141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q139
                                     have q143 := Oom.fuse_neg _ _ _ _ _ _ q124 rfl rfl rfl false false q142
                                     have q144 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q69 (Oom.dot (Int.negSucc 19) q121 Oom.dotZ)))) _ q118 q143
                                     have q145 := Oom.fuse_pos _ _ _ _ _ _ q82 rfl rfl rfl true _ q117 (Oom.FM.Forward.toHolds _ _ q144)
                                     have q146 := Oom.fuse_neg _ _ _ _ _ _ q78 rfl rfl rfl false false q145
                                     have q147 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
                                     have q148 := Oom.fuse_both _ _ _ _ _ _ q147 q4 (Int.ofNat 20) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999979) rfl
                                     have q149 := Oom.fuse_cancel _ _ _ _ _ _ q148 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 1) rfl
                                     have q150 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     let q152 := Oom.V (shield 1000000000000000000 * c.S)
                                     have q154 := fun (q151 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4 (Oom.dot (Int.negSucc 0) q152 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q152 q4 _ _ rfl) q151)
                                     have q155 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                     have q156 := Oom.fuse_left _ _ _ _ _ _ q155 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                     have q157 := Oom.fuse_cancel _ _ _ _ _ _ q156 q152 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q158 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q159 := Oom.fuse_both _ _ _ _ _ _ q157 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q158
                                     let q161 := Oom.V (shield 1000000000000000000 * c.dS)
                                     have q163 := fun (q160 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q161 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q161 _ _ _ rfl) q160)
                                     let q165 := Oom.V (shield 1000000000000000000 * c.R)
                                     have q167 := fun (q164 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q165 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q165 _ _ _ rfl) q164)
                                     let q169 := Oom.V (shield 1000000000000000000 * c.R0)
                                     have q171 := fun (q168 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q169 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q169 _ _ _ rfl) q168)
                                     have q172 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                     let q175 := Oom.V (shield 1000000000000000000 * c.M)
                                     have q177 := fun (q174 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q175 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q175 _ _ _ rfl) q174)
                                     have q178 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                     have q182 := fun (q180 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                       (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q180)
                                     have q183 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                     have q184 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q183)
                                     have q185 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                     have q187 := Oom.fuse_pos _ _ _ _ _ _ q186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q184
                                     have q188 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q189 := Oom.fuse_cancel _ _ _ _ _ _ q188 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q190 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                     have q191 := Oom.fuse_neg _ _ _ _ _ _ q190 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q187
                                     have q192 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q182 q191)
                                     have q193 := Oom.fuse_pos _ _ _ _ _ _ q179 rfl rfl rfl true _ Oom.miss_zero q192
                                     have q194 := Oom.fuse_left _ _ _ _ _ _ q155 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                     have q195 := Oom.fuse_cancel _ _ _ _ _ _ q194 q175 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q196 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                     have q197 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q196
                                     have q198 := Oom.fuse_neg _ _ _ _ _ _ q197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q193
                                     have q199 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q175 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q198
                                     have q200 := Oom.fuse_cancel _ _ _ _ _ _ q12 q175 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q201 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                     have q202 := Oom.fuse_pos _ _ _ _ _ _ q201 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q199)
                                     have q203 := Oom.fuse_left _ _ _ _ _ _ q3 q175 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q204 := Oom.fuse_cancel _ _ _ _ _ _ q203 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q196
                                     have q206 := Oom.fuse_neg _ _ _ _ _ _ q205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q202
                                     have q207 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q177 q206)
                                     have q208 := Oom.fuse_pos _ _ _ _ _ _ q173 rfl rfl rfl true _ Oom.miss_zero q207
                                     have q209 := Oom.fuse_left _ _ _ _ _ _ q155 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                     have q210 := Oom.fuse_cancel _ _ _ _ _ _ q209 q169 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q211 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                     have q212 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q211
                                     have q213 := Oom.fuse_neg _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q208
                                     have q214 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q169 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q213
                                     have q215 := Oom.fuse_cancel _ _ _ _ _ _ q12 q169 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 0) rfl
                                     have q217 := Oom.fuse_pos _ _ _ _ _ _ q216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q214)
                                     have q218 := Oom.fuse_left _ _ _ _ _ _ q3 q169 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q219 := Oom.fuse_cancel _ _ _ _ _ _ q218 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q211
                                     have q221 := Oom.fuse_neg _ _ _ _ _ _ q220 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q217
                                     have q222 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q171 q221)
                                     have q223 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q224 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 0) rfl
                                     have q225 := Oom.fuse_pos _ _ _ _ _ _ q224 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q222
                                     have q226 := Oom.fuse_left _ _ _ _ _ _ q155 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                     have q227 := Oom.fuse_cancel _ _ _ _ _ _ q226 q165 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q228 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q229 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q228
                                     have q230 := Oom.fuse_neg _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q225
                                     have q231 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q165 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q230
                                     have q232 := Oom.fuse_cancel _ _ _ _ _ _ q12 q165 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                     have q234 := Oom.fuse_pos _ _ _ _ _ _ q233 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q231)
                                     have q235 := Oom.fuse_left _ _ _ _ _ _ q3 q165 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q236 := Oom.fuse_cancel _ _ _ _ _ _ q235 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q228
                                     have q238 := Oom.fuse_neg _ _ _ _ _ _ q237 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q234
                                     have q239 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q167 q238)
                                     have q240 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q241 := Oom.fuse_both _ _ _ _ _ _ q240 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                     have q242 := Oom.fuse_pos _ _ _ _ _ _ q241 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q239
                                     have q243 := Oom.fuse_left _ _ _ _ _ _ q155 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                     have q244 := Oom.fuse_cancel _ _ _ _ _ _ q243 q161 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q245 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q246 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q245
                                     have q247 := Oom.fuse_neg _ _ _ _ _ _ q246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q242
                                     have q248 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q161 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q247
                                     have q249 := Oom.fuse_cancel _ _ _ _ _ _ q12 q161 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q250 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                     have q251 := Oom.fuse_pos _ _ _ _ _ _ q250 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q248)
                                     have q252 := Oom.fuse_left _ _ _ _ _ _ q3 q161 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q253 := Oom.fuse_cancel _ _ _ _ _ _ q252 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q245
                                     have q255 := Oom.fuse_neg _ _ _ _ _ _ q254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q251
                                     have q256 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q163 q255)
                                     have q257 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                     have q259 := Oom.fuse_pos _ _ _ _ _ _ q258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q256
                                     have q260 := Oom.fuse_neg _ _ _ _ _ _ q159 rfl rfl rfl false false q259
                                     have q261 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q152 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q260
                                     have q262 := Oom.fuse_cancel _ _ _ _ _ _ q12 q152 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                     have q264 := Oom.fuse_pos _ _ _ _ _ _ q263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q261)
                                     have q265 := Oom.fuse_left _ _ _ _ _ _ q3 q152 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q266 := Oom.fuse_cancel _ _ _ _ _ _ q265 q4 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q267 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q158
                                     have q268 := Oom.fuse_neg _ _ _ _ _ _ q267 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q264
                                     have q269 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q154 q268)
                                     have q270 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980)
                                       (Int.ofNat 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                     have q271 := Oom.fuse_cancel _ _ _ _ _ _ q270 q4 (Int.negSucc 9999999999999999979) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q272 := @Eq.refl ℤ (Int.negSucc 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q273 := Oom.fuse_both _ _ _ _ _ _ q271 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 0) q272
                                     have q274 := Oom.fuse_pos _ _ _ _ _ _ q273 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q269
                                     have q277 := fun (q275 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) =>
                                       Oom.Laws.V_le _ _ (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q275)
                                     have q278 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                     have q279 := Oom.fuse_left _ _ _ _ _ _ q278 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q280 := Oom.fuse_cancel _ _ _ _ _ _ q279 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q281 := Oom.fuse_both _ _ _ _ _ _ q280 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q282 := Oom.fuse_cancel _ _ _ _ _ _ q12 q4 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                     have q283 := Oom.fuse_cancel _ _ _ _ _ _ q282 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q285 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q4 Oom.dotZ)))
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                     have q286 := Oom.fuse_pos _ _ _ _ _ _ q284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q285
                                     have q287 := Oom.fuse_neg _ _ _ _ _ _ q281 rfl rfl rfl false false q286
                                     have q288 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q277 q287)
                                     have q289 := Oom.fuse_pos _ _ _ _ _ _ q150 rfl rfl rfl true _ q274 q288
                                     have q290 := Oom.fuse_cancel _ _ _ _ _ _ q63 q64 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q291 := Oom.fuse_both _ _ _ _ _ _ q290 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q292 := Oom.fuse_neg _ _ _ _ _ _ q291 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q289
                                     have q293 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q74 q146 q292)
                                     have q294 := Oom.fuse_cancel _ _ _ _ _ _ q58 q64 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q295 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q296 := Oom.fuse_pos _ _ _ _ _ _ q295 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q293
                                     have q297 := Oom.fuse_neg _ _ _ _ _ _ q67 rfl rfl rfl false false q296
                                     have q298 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q44 (Oom.dot (Int.ofNat 1) q64 Oom.dotZ)))) _ q61 q297
                                     have q299 := Oom.fuse_pos _ _ _ _ _ _ q60 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q298)
                                     have q300 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 300 :)) _ (shield_eq 300) (@Eq.refl Bool true)
                                     have q301 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 300)
                                     have q302 := Oom.fuse_right _ _ _ _ _ _ q301 q4 (Int.negSucc 299) (Int.ofNat 1) rfl
                                     have q303 := Oom.fuse_left _ _ _ _ _ _ q302 q121 (Int.negSucc 299) (Int.negSucc 0) rfl
                                     have q304 := Oom.fuse_cancel _ _ _ _ _ _ q303 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q306 := Oom.fuse_neg _ _ _ _ _ _ q305 rfl rfl rfl false false q142
                                     have q307 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q43 (Oom.dot (Int.negSucc 299) q121 Oom.dotZ)))) _ q300 q306
                                     have q308 := Oom.fuse_pos _ _ _ _ _ _ q56 rfl rfl rfl true _ q299 (Oom.FM.Forward.toHolds _ _ q307)
                                     have q309 := Oom.fuse_neg _ _ _ _ _ _ q51 rfl rfl rfl false false q308
                                     have q310 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999680)
                                       (Int.ofNat 9999999999999999680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                     have q311 := Oom.fuse_cancel _ _ _ _ _ _ q310 q4 (Int.negSucc 9999999999999999679) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q312 := @Eq.refl ℤ (Int.negSucc 9999999999999999680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q313 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 0) q312
                                     have q314 := Oom.fuse_pos _ _ _ _ _ _ q313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q269
                                     have q315 := Oom.fuse_both _ _ _ _ _ _ q147 q4 (Int.ofNat 320) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999679) rfl
                                     have q316 := Oom.fuse_cancel _ _ _ _ _ _ q315 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 1) rfl
                                     have q317 := Oom.fuse_both _ _ _ _ _ _ q316 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q318 := Oom.fuse_pos _ _ _ _ _ _ q317 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q314 q288
                                     have q319 := Oom.fuse_cancel _ _ _ _ _ _ q37 q38 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q321 := Oom.fuse_neg _ _ _ _ _ _ q320 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q318
                                     have q322 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q47 q309 q321)
                                     have q323 := Oom.fuse_cancel _ _ _ _ _ _ q33 q38 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q325 := Oom.fuse_pos _ _ _ _ _ _ q324 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q322
                                     have q326 := Oom.fuse_neg _ _ _ _ _ _ q41 rfl rfl rfl false false q325
                                     have q327 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card I)) (Oom.dot (Int.ofNat 1) q38 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ hi) q326
                                     have q328 := Oom.fuse_pos _ _ _ _ _ _ q35 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q327)
                                     have q330 := peak_le (fun (q329 : I) => Nat.le_refl (probe c))
                                     have q331 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 256) (Int.negSucc 255) rfl
                                     have q332 := Oom.fuse_left _ _ _ _ _ _ q331 (Oom.L (probe c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q333 := Oom.fuse_cancel _ _ _ _ _ _ q332 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q334 := Oom.fuse_both _ _ _ _ _ _ q333 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q335 := Oom.eq_le (probe c) _ (@Eq.refl ℕ (c.p ^ shield 256 :))
                                     have q336 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 256 :)) _ (shield_eq 256) (@Eq.refl Bool true)
                                     have q337 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 256)
                                     have q338 := Oom.fuse_right _ _ _ _ _ _ q337 q4 (Int.ofNat 256) (Int.negSucc 0) rfl
                                     have q339 := Oom.fuse_left _ _ _ _ _ _ q338 q121 (Int.ofNat 256) (Int.ofNat 1) rfl
                                     let q340 := Oom.L (c.p ^ shield 256)
                                     have q341 := Oom.fuse_cancel _ _ _ _ _ _ q339 q340 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q342 := Oom.fuse_both _ _ _ _ _ _ q341 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q343 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                     have q344 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q345 := Oom.fuse_left _ _ _ _ _ _ q344 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q346 := Oom.fuse_cancel _ _ _ _ _ _ q345 q121 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q347 := Oom.fuse_both _ _ _ _ _ _ q346 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q348 := Oom.fuse_cancel _ _ _ _ _ _ q12 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q349 := Oom.fuse_cancel _ _ _ _ _ _ q348 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q350 := Oom.fuse_both _ _ _ _ _ _ q349 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q351 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                     have q352 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q4 Oom.dotZ)) :) q351
                                     have q353 := Oom.fuse_pos _ _ _ _ _ _ q350 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q352
                                     have q354 := Oom.fuse_neg _ _ _ _ _ _ q347 rfl rfl rfl false false q353
                                     have q355 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q121 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _ q343 q354
                                     have q356 := Oom.fuse_cancel _ _ _ _ _ _ q348 q121 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q357 := Oom.fuse_both _ _ _ _ _ _ q356 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q358 := Oom.fuse_pos _ _ _ _ _ _ q357 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q355)
                                     have q359 := Oom.fuse_neg _ _ _ _ _ _ q342 rfl rfl rfl false false q358
                                     have q360 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 256) (Int.ofNat 256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                     have q361 := Oom.fuse_cancel _ _ _ _ _ _ q360 q4 (Int.negSucc 255) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q362 := @Eq.refl ℤ (Int.negSucc 256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q363 := Oom.fuse_both _ _ _ _ _ _ q361 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 0) q362
                                     have q364 := Oom.fuse_pos _ _ _ _ _ _ q363 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q269
                                     have q365 := Oom.fuse_cancel _ _ _ _ _ _ q331 q340 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q366 := Oom.fuse_both _ _ _ _ _ _ q365 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q367 := Oom.fuse_neg _ _ _ _ _ _ q366 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q364
                                     have q368 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q340 (Oom.dot (Int.ofNat 256) q121 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q340 Oom.dotZ))) _ q336 q359 q367
                                     have q369 := Oom.fuse_cancel _ _ _ _ _ _ q12 q4 (Int.negSucc 255) (Int.ofNat 256) rfl
                                     have q370 := Oom.fuse_cancel _ _ _ _ _ _ q369 q340 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q371 := Oom.fuse_both _ _ _ _ _ _ q370 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q372 := Oom.fuse_pos _ _ _ _ _ _ q371 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q368)
                                     have q373 := Oom.fuse_left _ _ _ _ _ _ q331 q340 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q374 := Oom.fuse_cancel _ _ _ _ _ _ q373 (Oom.L (probe c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q375 := Oom.fuse_both _ _ _ _ _ _ q374 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q376 := Oom.fuse_neg _ _ _ _ _ _ q375 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q372
                                     have q377 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (probe c)) (Oom.dot (Int.ofNat 1) q340 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q335) q376
                                     have q378 := Oom.fuse_cancel _ _ _ _ _ _ q369 (Oom.L (probe c)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q379 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q380 := Oom.fuse_pos _ _ _ _ _ _ q379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q377)
                                     have q381 := Oom.fuse_neg _ _ _ _ _ _ q334 rfl rfl rfl false false q380
                                     have q382 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q18 (Oom.dot (Int.ofNat 1) (Oom.L (probe c)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q330) q381
                                     have q383 := Oom.fuse_pos _ _ _ _ _ _ q31 rfl rfl rfl true _ q328 (Oom.FM.Forward.toHolds _ _ q382)
                                     have q384 := Oom.fuse_neg _ _ _ _ _ _ q26 rfl rfl rfl false false q383
                                     have q385 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999936)
                                       (Int.ofNat 9999999999999999936000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                     have q386 := Oom.fuse_cancel _ _ _ _ _ _ q385 q4 (Int.negSucc 9999999999999999935) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q387 := @Eq.refl ℤ (Int.negSucc 9999999999999999936000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q388 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 0) q387
                                     have q389 := Oom.fuse_pos _ _ _ _ _ _ q388 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q269
                                     have q390 := Oom.fuse_both _ _ _ _ _ _ q147 q4 (Int.ofNat 64) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999935) rfl
                                     have q391 := Oom.fuse_cancel _ _ _ _ _ _ q390 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 1) rfl
                                     have q392 := Oom.fuse_both _ _ _ _ _ _ q391 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q393 := Oom.fuse_pos _ _ _ _ _ _ q392 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q389 q288
                                     have q394 := Oom.fuse_cancel _ _ _ _ _ _ q6 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q395 := Oom.fuse_both _ _ _ _ _ _ q394 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q396 := Oom.fuse_neg _ _ _ _ _ _ q395 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q393
                                     have q397 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q22 q384 q396)
                                     have q398 := Oom.fuse_pos _ _ _ _ _ _ q16 rfl rfl rfl true _ Oom.miss_zero q397
                                     have q399 := Oom.fuse_neg _ _ _ _ _ _ q11 rfl rfl rfl false false q398
                                     have q400 := Oom.fuse_both _ _ _ _ _ _ q12 q4 (Int.negSucc 63) (Int.ofNat 20) (Int.negSucc 43) rfl
                                     have q401 := Oom.fuse_cancel _ _ _ _ _ _ q400 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                     have q402 := Oom.fuse_cancel _ _ _ _ _ _ q401 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q403 := Oom.fuse_both _ _ _ _ _ _ q402 Oom.dotU (Int.ofNat 0) (Int.negSucc 2) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                     have q404 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 44) (Int.ofNat 44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003)
                                     have q405 := Oom.fuse_cancel _ _ _ _ _ _ q404 q4 (Int.negSucc 43) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q406 := @Eq.refl ℤ (Int.negSucc 44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002)
                                     have q407 := Oom.fuse_both _ _ _ _ _ _ q405 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 0) q406
                                     have q408 := Oom.fuse_pos _ _ _ _ _ _ q407 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q269
                                     let q410 := Oom.L (8 * ar * c.q)
                                     have q413 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 20) (Int.negSucc 19) rfl
                                     have q414 := Oom.fuse_right _ _ _ _ _ _ q413 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                     have q415 := Oom.fuse_left _ _ _ _ _ _ q414 q410 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q416 := Oom.fuse_cancel _ _ _ _ _ _ q415 q9 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q417 := Oom.fuse_both _ _ _ _ _ _ q416 Oom.dotU (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 3) rfl
                                     have q418 := Oom.fuse_cancel _ _ _ _ _ _ q12 q4 (Int.negSucc 19) (Int.ofNat 20) rfl
                                     have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                     have q420 := Oom.fuse_cancel _ _ _ _ _ _ q419 q410 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q421 := Oom.fuse_both _ _ _ _ _ _ q420 Oom.dotU (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q422 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (8 * ar * c.q))
                                     let q423 := Oom.L (8 * ar)
                                     have q424 := Oom.fuse_left _ _ _ _ _ _ q414 q44 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q425 := Oom.fuse_left _ _ _ _ _ _ q424 q423 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q426 := Oom.fuse_cancel _ _ _ _ _ _ q425 q410 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q427 := Oom.fuse_both _ _ _ _ _ _ q426 Oom.dotU (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                     have q428 := Oom.fuse_left _ _ _ _ _ _ q12 q4 (Int.negSucc 19) (Int.negSucc 19) rfl
                                     have q429 := Oom.fuse_left _ _ _ _ _ _ q428 (Oom.V c.dJ) (Int.ofNat 10) (Int.ofNat 10) rfl
                                     have q430 := Oom.fuse_left _ _ _ _ _ _ q429 q44 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q431 := Oom.fuse_cancel _ _ _ _ _ _ q430 q423 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q432 := Oom.fuse_both _ _ _ _ _ _ q431 Oom.dotU (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 0) rfl
                                     have q435 := fun (q433 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q44 q71))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.q_eq c)))
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q64 q44 _ q71 rfl) q433)
                                     let q438 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q69 Oom.dotZ)
                                     have q439 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                     have q440 := Oom.binary_eq _ _ (Scale.H_eq c) (Binary.pow c.dH q439)
                                     have q441 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q439)
                                     have q443 := fun (q436 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q64 (Oom.dot (Int.ofNat 1) q69 (Oom.dot (Int.negSucc 0) (Oom.L c.H) Oom.dotZ)))))
                                       (q437 : Oom.Miss false q438) => Oom.Laws.L_div_exact _ _ _ rfl q440 (Binary.pow 20 q441) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q64 _ _ _ (@Oom.Order.step _ _ _ q69 _ _ rfl) rfl) q436) q437
                                     have q444 := Oom.fuse_left _ _ _ _ _ _ q414 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q445 := Oom.fuse_left _ _ _ _ _ _ q444 q69 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q446 := Oom.fuse_cancel _ _ _ _ _ _ q445 q64 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q447 := Oom.fuse_both _ _ _ _ _ _ q446 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q448 := Oom.fuse_left _ _ _ _ _ _ q418 (Oom.V c.dJ) (Int.ofNat 10) (Int.ofNat 10) rfl
                                     have q449 := Oom.fuse_left _ _ _ _ _ _ q448 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q450 := Oom.fuse_cancel _ _ _ _ _ _ q449 q69 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q451 := Oom.fuse_both _ _ _ _ _ _ q450 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q454 := fun (q452 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) q85 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                       (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q85 _ _ _ rfl) q452)
                                     have q455 := Oom.fuse_right _ _ _ _ _ _ q3 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                     have q456 := Oom.fuse_left _ _ _ _ _ _ q455 q85 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q457 := Oom.fuse_cancel _ _ _ _ _ _ q456 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q458 := Oom.fuse_both _ _ _ _ _ _ q457 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q459 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH :))
                                     have q462 := fun (q460 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dH) (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _
                                       (Oom.eq_bwd _ _ (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q460)
                                     have q463 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                     have q464 := Oom.fuse_cancel _ _ _ _ _ _ q463 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q465 := Oom.fuse_both _ _ _ _ _ _ q464 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q466 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                     have q467 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (10 * c.dJ)) (Oom.dot (Int.negSucc 9) (Oom.V c.dJ) Oom.dotZ))) q466
                                     have q468 := Oom.fuse_pos _ _ _ _ _ _ q465 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q467
                                     have q469 := Oom.fuse_left _ _ _ _ _ _ q455 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q470 := Oom.fuse_cancel _ _ _ _ _ _ q469 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q471 := Oom.fuse_both _ _ _ _ _ _ q470 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q472 := Oom.fuse_neg _ _ _ _ _ _ q471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q468
                                     have q473 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q462 q472)
                                     have q474 := Oom.fuse_cancel _ _ _ _ _ _ q463 (Oom.V c.dH) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q475 := Oom.fuse_both _ _ _ _ _ _ q474 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q476 := Oom.fuse_pos _ _ _ _ _ _ q475 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q473
                                     have q477 := Oom.fuse_left _ _ _ _ _ _ q455 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q478 := Oom.fuse_cancel _ _ _ _ _ _ q477 q85 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q479 := Oom.fuse_both _ _ _ _ _ _ q478 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q480 := Oom.fuse_neg _ _ _ _ _ _ q479 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q476
                                     have q481 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q85 (Oom.dot (Int.negSucc 0) (Oom.V c.dH) Oom.dotZ)))) _ q459 q480
                                     have q482 := Oom.fuse_cancel _ _ _ _ _ _ q463 q85 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q483 := Oom.fuse_both _ _ _ _ _ _ q482 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q484 := Oom.fuse_pos _ _ _ _ _ _ q483 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q481)
                                     have q485 := Oom.fuse_neg _ _ _ _ _ _ q458 rfl rfl rfl false false q484
                                     have q486 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q454 q485)
                                     have q487 := Oom.fuse_cancel _ _ _ _ _ _ q463 (Oom.L c.H) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q488 := Oom.fuse_both _ _ _ _ _ _ q487 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q489 := Oom.fuse_pos _ _ _ _ _ _ q488 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q486
                                     have q490 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ 20 :)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                     have q491 := Oom.fuse_right _ _ _ _ _ _ q119 q4 (Int.ofNat 20) (Int.negSucc 0) rfl
                                     have q492 := Oom.fuse_left _ _ _ _ _ _ q491 q121 (Int.ofNat 20) (Int.ofNat 1) rfl
                                     have q493 := Oom.fuse_cancel _ _ _ _ _ _ q492 q69 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q494 := Oom.fuse_both _ _ _ _ _ _ q493 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q495 := Oom.fuse_neg _ _ _ _ _ _ q494 rfl rfl rfl false false q358
                                     have q496 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                     have q497 := Oom.fuse_cancel _ _ _ _ _ _ q496 q4 (Int.negSucc 19) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q498 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q499 := Oom.fuse_both _ _ _ _ _ _ q497 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 0) q498
                                     have q500 := Oom.fuse_pos _ _ _ _ _ _ q499 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q269
                                     have q501 := Oom.fuse_cancel _ _ _ _ _ _ q413 q69 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q502 := Oom.fuse_both _ _ _ _ _ _ q501 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q503 := Oom.fuse_neg _ _ _ _ _ _ q502 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q500
                                     have q504 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q69 (Oom.dot (Int.ofNat 20) q121 Oom.dotZ)))) (Oom.Miss false q438) _ q490 q495 q503
                                     have q505 := Oom.fuse_pos _ _ _ _ _ _ q451 rfl rfl rfl true _ q489 (Oom.FM.Forward.toHolds _ _ q504)
                                     have q506 := Oom.fuse_neg _ _ _ _ _ _ q447 rfl rfl rfl false false q505
                                     have q507 := Oom.fuse_right _ _ _ _ _ _ q12 q4 (Int.negSucc 19) (Int.negSucc 19) rfl
                                     have q508 := Oom.fuse_cancel _ _ _ _ _ _ q507 q69 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q509 := Oom.fuse_both _ _ _ _ _ _ q508 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q510 := Oom.fuse_pos _ _ _ _ _ _ q499 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q269
                                     have q511 := Oom.fuse_pos _ _ _ _ _ _ q509 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q510 (Oom.FM.Forward.toHolds _ _ q144)
                                     let q512 := Oom.dot (Int.negSucc 9) (Oom.V c.dJ) (Oom.dot (Int.ofNat 20) q4 Oom.dotZ)
                                     have q513 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q64 q512))) _ q511
                                     have q514 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q443 q506 q513)
                                     have q515 := Oom.fuse_cancel _ _ _ _ _ _ q419 q64 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q516 := Oom.fuse_both _ _ _ _ _ _ q515 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q517 := Oom.fuse_pos _ _ _ _ _ _ q516 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q514
                                     have q518 := Oom.fuse_left _ _ _ _ _ _ q414 q64 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q519 := Oom.fuse_cancel _ _ _ _ _ _ q518 q44 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q520 := Oom.fuse_both _ _ _ _ _ _ q519 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q521 := Oom.fuse_neg _ _ _ _ _ _ q520 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q517
                                     have q522 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q435 q521)
                                     have q523 := Oom.fuse_cancel _ _ _ _ _ _ q419 q44 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q524 := Oom.fuse_both _ _ _ _ _ _ q523 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q525 := Oom.fuse_pos _ _ _ _ _ _ q524 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q522
                                     have q530 := fun (q526 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q423 (Oom.dot (Int.negSucc 0) (Oom.L ar) (Oom.dot (Int.negSucc 0) (Oom.L 8) Oom.dotZ)))))
                                       (q527 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 8) Oom.dotZ))) (q528 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                       (Oom.L ar) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q423 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q526) q527 q528
                                     have q531 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L 8) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q532 := Oom.fuse_left _ _ _ _ _ _ q531 (Oom.L ar) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q533 := Oom.fuse_cancel _ _ _ _ _ _ q532 q423 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q534 := Oom.fuse_both _ _ _ _ _ _ q533 Oom.dotU (Int.ofNat 0) (Int.negSucc 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                     have q537 := fun (q535 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L ar) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ ha
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q535)
                                     have q538 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q539 := Oom.fuse_cancel _ _ _ _ _ _ q538 (Oom.L ar) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q540 := Oom.fuse_both _ _ _ _ _ _ q539 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q541 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q542 := Oom.fuse_both _ _ _ _ _ _ q541 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q543 := Oom.fuse_pos _ _ _ _ _ _ q542 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
                                     have q544 := Oom.fuse_neg _ _ _ _ _ _ q540 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q543
                                     have q545 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q537 q544)
                                     have q546 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.L 8) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q547 := Oom.fuse_cancel _ _ _ _ _ _ q546 (Oom.L ar) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q548 := Oom.fuse_both _ _ _ _ _ _ q547 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
                                     have q549 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L 8) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q550 := Oom.fuse_both _ _ _ _ _ _ q549 Oom.dotU (Int.ofNat 3) (Int.negSucc 2) (Int.ofNat 0) rfl
                                     have q551 := Oom.fuse_pos _ _ _ _ _ _ q550 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 8 rfl 3 (@Eq.refl Bool true)))
                                     have q552 := Oom.fuse_pos _ _ _ _ _ _ q548 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q551 q545
                                     have q553 := Oom.fuse_neg _ _ _ _ _ _ q534 rfl rfl rfl false false q552
                                     have q554 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
                                     have q555 := Oom.fuse_cancel _ _ _ _ _ _ q554 (Oom.L 8) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q556 := Oom.fuse_both _ _ _ _ _ _ q555 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 0) rfl
                                     have q557 := Oom.fuse_pos _ _ _ _ _ _ q556 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 8 rfl 3 (@Eq.refl Bool true)))
                                     let q558 := Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) q423 Oom.dotZ)
                                     have q559 := Oom.FM.Forward.constImp (Oom.Miss false q558) _ q557
                                     have q560 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L ar) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q561 := Oom.fuse_both _ _ _ _ _ _ q560 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q562 := Oom.fuse_pos _ _ _ _ _ _ q561 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q545
                                     have q563 := Oom.FM.Forward.constImp (Oom.Miss false q558) _ q562
                                     have q564 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q530 q553 q559 q563)
                                     have q565 := Oom.fuse_pos _ _ _ _ _ _ q432 rfl rfl rfl true _ q525 q564
                                     have q566 := Oom.fuse_neg _ _ _ _ _ _ q427 rfl rfl rfl false false q565
                                     let q567 := Oom.dot (Int.negSucc 2) Oom.dotU (Oom.dot (Int.ofNat 1) q410 q512)
                                     have q568 := Oom.fuse_cancel _ _ _ _ _ _ q554 q423 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q569 := Oom.fuse_both _ _ _ _ _ _ q568 Oom.dotU (Int.negSucc 0) (Int.negSucc 2) (Int.negSucc 0) rfl
                                     have q570 := Oom.fuse_pos _ _ _ _ _ _ q569 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q564
                                     have q571 := Oom.FM.Forward.constImp (Oom.Miss false q567) _ q570
                                     have q572 := Oom.fuse_right _ _ _ _ _ _ q12 q4 (Int.ofNat 20) (Int.ofNat 20) rfl
                                     have q573 := Oom.fuse_right _ _ _ _ _ _ q572 (Oom.V c.dJ) (Int.negSucc 9) (Int.negSucc 9) rfl
                                     have q574 := Oom.fuse_cancel _ _ _ _ _ _ q573 q44 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q575 := Oom.fuse_both _ _ _ _ _ _ q574 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q576 := Oom.fuse_pos _ _ _ _ _ _ q273 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q269
                                     have q577 := Oom.fuse_pos _ _ _ _ _ _ q150 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q576 q288
                                     have q578 := Oom.fuse_pos _ _ _ _ _ _ q575 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q577 q522
                                     have q579 := Oom.FM.Forward.constImp (Oom.Miss false q567) _ q578
                                     have q580 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q410 (Oom.dot (Int.negSucc 0) q423 (Oom.dot (Int.negSucc 0) q44 Oom.dotZ))))) (Oom.Miss false
                                       (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q423 Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q44 Oom.dotZ))) _ q422 q566 q571 q579
                                     have q581 := Oom.fuse_pos _ _ _ _ _ _ q421 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q580)
                                     have q582 := Oom.fuse_neg _ _ _ _ _ _ q417 rfl rfl rfl true true q581
                                     have q586 := fun (q1 : Nat.lt (OfNat.ofNat (nat_lit 8) * ar * c.q) (∑ i : I, probe c)) => have q412 := (fun (q409 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot
                                       (Int.negSucc 0) q410 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q410 q9 _ _ rfl) q409) :); have q583 := (Oom.FM.Forward.toHolds _ _
                                       (Oom.FM.Forward.lift1 _ _ q412 q582) :); have q584 := (Oom.fuse_pos _ _ _ _ _ _ q403 rfl rfl rfl false _ q408 q583 :);
                                       (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q9 (Oom.dot (Int.ofNat 1) q7 Oom.dotZ)))) _ q2 q399 q584 :)
                                     exact Nat.le_of_not_gt q586))]
  exact finish_clip _ _

/-- Scan for terminal job returning product of signs. -/
lemma scan_sign [Fintype I] (f : I → Inbox c → SignType) (time : I → Inbox c → ℕ)
    (h : ∀ i, Read (f i) (time i)) (hi : Nat.card I ≤ c.q) :
    ∃ p : c.Processor, ∀ ar x, (∀ i, time i x ≤ maxLap c) →
      (∑ i, time i x) ≤ 8 * ar * c.q →
      p.eval ar x = ∏ i, f i x := by
  obtain ⟨p, hp⟩ := scan Additive.toMul (fun a x => a * Additive.toMul x)
    (fun _ _ => rfl) id _ _ (fun i => (h i).map Additive.ofMul)
    (maxLap c) (by
      apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := 2 ^ maxLap c
       let q3 := 1 + Nat.card I * q2
       let q4 := Nat.clog 2 (q3 * Nat.card SignType)
       let q5 := Oom.L q4
       have q6 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
       have q7 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.V c.dp) (Int.ofNat 3000) (Int.negSucc 2999) rfl
       let q8 := Nat.clog 2 q3
       let q9 := Oom.L (q8 + Nat.clog 2 (Nat.card SignType))
       have q10 := Oom.fuse_left _ _ _ _ _ _ q7 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q11 := Oom.fuse_cancel _ _ _ _ _ _ q10 q5 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) rfl
       have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
       have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.dp) (Int.negSucc 2999) (Int.ofNat 3000) rfl
       have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
       have q17 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q8 + Nat.clog 2 (Nat.card SignType)))
       let q18 := Nat.clog 2 (Nat.card I * q2)
       let q19 := max (Nat.clog 2 1) q18
       have q20 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q19 + 1)))
       have q21 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
       have q22 := Oom.fuse_left _ _ _ _ _ _ q21 (Oom.V c.dp) (Int.negSucc 2999) (Int.negSucc 1499) rfl
       have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q25 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1500) (Int.ofNat 1)
       have q26 := Oom.fuse_right _ _ _ _ _ _ q25 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1499999999999999999999999999999999999999) rfl
       have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V c.dp) (Int.negSucc 1499) (Int.ofNat 1) rfl
       have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       let q30 := Oom.V (shield 1000000000000000000 * c.R)
       have q32 := fun (q29 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q30 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q30 _ _ _ rfl) q29)
       have q33 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
       have q34 := Oom.fuse_left _ _ _ _ _ _ q33 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
       have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q30 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q36 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
       have q37 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q36
       let q39 := Oom.V (shield 1000000000000000000 * c.R0)
       have q41 := fun (q38 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q39 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q39 _ _ _ rfl) q38)
       have q42 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
       let q45 := Oom.V (shield 1000000000000000000 * c.M)
       have q47 := fun (q44 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q45 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q45 _ _ _ rfl) q44)
       have q48 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
       have q52 := fun (q50 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q50)
       have q53 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
       have q54 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q53)
       have q55 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
       have q57 := Oom.fuse_pos _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q54
       have q58 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
       have q61 := Oom.fuse_neg _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q57
       have q62 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q52 q61)
       have q63 := Oom.fuse_pos _ _ _ _ _ _ q49 rfl rfl rfl true _ Oom.miss_zero q62
       have q64 := Oom.fuse_left _ _ _ _ _ _ q33 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
       have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 q45 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q66 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
       have q67 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q66
       have q68 := Oom.fuse_neg _ _ _ _ _ _ q67 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q63
       have q69 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q45 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (@shield_eq _)) q68
       have q70 := Oom.fuse_cancel _ _ _ _ _ _ q13 q45 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
       have q72 := Oom.fuse_pos _ _ _ _ _ _ q71 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q69)
       have q73 := Oom.fuse_left _ _ _ _ _ _ q6 q45 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q66
       have q76 := Oom.fuse_neg _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q72
       have q77 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q47 q76)
       have q78 := Oom.fuse_pos _ _ _ _ _ _ q43 rfl rfl rfl true _ Oom.miss_zero q77
       have q79 := Oom.fuse_left _ _ _ _ _ _ q33 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
       have q80 := Oom.fuse_cancel _ _ _ _ _ _ q79 q39 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q81 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
       have q82 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q81
       have q83 := Oom.fuse_neg _ _ _ _ _ _ q82 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q78
       have q84 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q39 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (@shield_eq _)) q83
       have q85 := Oom.fuse_cancel _ _ _ _ _ _ q13 q39 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
       have q87 := Oom.fuse_pos _ _ _ _ _ _ q86 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q84)
       have q88 := Oom.fuse_left _ _ _ _ _ _ q6 q39 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q81
       have q91 := Oom.fuse_neg _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q87
       have q92 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q41 q91)
       have q93 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
       have q95 := Oom.fuse_pos _ _ _ _ _ _ q94 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q92
       have q96 := Oom.fuse_neg _ _ _ _ _ _ q37 rfl rfl rfl false false q95
       have q97 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q30 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (@shield_eq _)) q96
       have q98 := Oom.fuse_cancel _ _ _ _ _ _ q13 q30 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 0) rfl
       have q100 := Oom.fuse_pos _ _ _ _ _ _ q99 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q97)
       have q101 := Oom.fuse_left _ _ _ _ _ _ q6 q30 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q102 := Oom.fuse_cancel _ _ _ _ _ _ q101 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q36
       have q104 := Oom.fuse_neg _ _ _ _ _ _ q103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q100
       have q105 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q32 q104)
       have q106 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1500000000000000000000000000000000000000) (Int.ofNat 1500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q107 := Oom.fuse_cancel _ _ _ _ _ _ q106 (Oom.V c.dS) (Int.negSucc 1499999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q108 := @Eq.refl ℤ (Int.negSucc 1500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q109 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q108
       have q110 := Oom.fuse_pos _ _ _ _ _ _ q109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q105
       let q112 := Oom.V (shield 1000000000000000000 * c.S)
       have q114 := fun (q111 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dp) (Oom.dot (Int.negSucc 0) q112 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q112 _ _ _ rfl) q111)
       have q115 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
       have q116 := Oom.fuse_left _ _ _ _ _ _ q115 q112 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q117 := Oom.fuse_cancel _ _ _ _ _ _ q116 (Oom.V c.dp) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q119 := Oom.fuse_right _ _ _ _ _ _ q33 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
       have q120 := Oom.fuse_left _ _ _ _ _ _ q119 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
       have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 q112 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q125 := fun (q123 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dS)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q123)
       have q126 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
       have q127 := Oom.fuse_left _ _ _ _ _ _ q126 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q128 := Oom.fuse_cancel _ _ _ _ _ _ q127 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q130 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.dS) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
       have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q133 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dS)) (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))
         (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
       have q134 := Oom.fuse_pos _ _ _ _ _ _ q132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q133
       have q135 := Oom.fuse_neg _ _ _ _ _ _ q129 rfl rfl rfl false false q134
       have q136 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q125 q135)
       have q137 := Oom.fuse_cancel _ _ _ _ _ _ q130 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q139 := Oom.fuse_pos _ _ _ _ _ _ q138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q136
       have q140 := Oom.fuse_neg _ _ _ _ _ _ q122 rfl rfl rfl false false q139
       have q141 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q112 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (shield_eq 1000000000000000000)) q140
       have q142 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.dS) (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
       have q143 := Oom.fuse_cancel _ _ _ _ _ _ q142 q112 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q145 := Oom.fuse_pos _ _ _ _ _ _ q144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q141)
       have q146 := Oom.fuse_neg _ _ _ _ _ _ q118 rfl rfl rfl false false q145
       have q147 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q114 q146)
       have q148 := Oom.fuse_pos _ _ _ _ _ _ q28 rfl rfl rfl true _ q110 q147
       have q149 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
       have q150 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q151 := Oom.fuse_cancel _ _ _ _ _ _ q150 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q153 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
       have q155 := Oom.fuse_pos _ _ _ _ _ _ q154 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
       have q156 := Oom.fuse_neg _ _ _ _ _ _ q152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q155
       have q157 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q149)) q156
       have q158 := Oom.fuse_pos _ _ _ _ _ _ q24 rfl rfl rfl true _ q148 (Oom.FM.Forward.toHolds _ _ q157)
       have q159 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
       let q160 := Oom.L q19
       have q161 := Oom.fuse_cancel _ _ _ _ _ _ q159 q160 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q162 := Oom.fuse_both _ _ _ _ _ _ q161 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q163 := Oom.fuse_neg _ _ _ _ _ _ q162 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q158
       have q164 := @Eq.refl ℕ (Nat.clog 2 (Nat.card I) + Nat.clog 2 q2)
       have q165 := Oom.fuse_right _ _ _ _ _ _ q21 (Oom.V c.dS) (Int.ofNat 2) (Int.ofNat 1) rfl
       have q166 := Oom.fuse_left _ _ _ _ _ _ q165 (Oom.V c.dp) (Int.negSucc 2999) (Int.negSucc 1499) rfl
       have q167 := Oom.fuse_cancel _ _ _ _ _ _ q166 (Oom.L (Nat.clog 2 (Nat.card I))) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 4))
       have q169 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1499999999999999999999999999999999999999) (Int.ofNat 1499999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999999999999999999998)
       have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 (Oom.V c.dS) (Int.negSucc 1499999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q171 := @Eq.refl ℤ (Int.negSucc 1499999999999999999999999999999999999998999999999999999999999999999999999999999999999999999999999999999999999997)
       have q172 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q171
       have q173 := Oom.fuse_pos _ _ _ _ _ _ q172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q105
       have q174 := Oom.fuse_both _ _ _ _ _ _ q25 (Oom.V c.dS) (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1499999999999999999999999999999999999998) rfl
       have q175 := Oom.fuse_cancel _ _ _ _ _ _ q174 (Oom.V c.dp) (Int.negSucc 1499) (Int.ofNat 1) rfl
       have q176 := Oom.fuse_both _ _ _ _ _ _ q175 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
       have q177 := Oom.fuse_pos _ _ _ _ _ _ q176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q173 q147
       have q178 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.V c.dS) (Int.ofNat 2) (Int.negSucc 1) rfl
       have q179 := Oom.fuse_left _ _ _ _ _ _ q178 (Oom.L (Nat.clog 2 c.q)) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q180 := Oom.fuse_cancel _ _ _ _ _ _ q179 (Oom.L (Nat.clog 2 (Nat.card I))) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
       have q182 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.q_eq c)))
       have q183 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.H_eq c)))
       have q184 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dH))
       have q185 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
       let q187 := Oom.L (10 * c.dJ)
       have q189 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (10 * c.dJ))
       have q191 := fun (q186 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q187 (Oom.dot (Int.ofNat 1) (Oom.L c.dJ) (Oom.dot (Int.ofNat 1) (Oom.L 10) Oom.dotZ))))) (q188 : Oom.Miss false (Oom.dot
         (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q187 Oom.dotZ))) => And.left q189 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q187 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q186) q188
       have q192 := Oom.fuse_left _ _ _ _ _ _ q178 (Oom.L 10) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q193 := Oom.fuse_left _ _ _ _ _ _ q192 (Oom.L c.dJ) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 q187 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
       have q196 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.dS) (Int.negSucc 1) (Int.ofNat 2) rfl
       have q197 := Oom.fuse_left _ _ _ _ _ _ q196 (Oom.L 10) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 (Oom.L c.dJ) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
       have q200 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dJ_eq c))
       have q201 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.S ^ 2 :)) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
       have q202 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
       have q203 := Oom.fuse_right _ _ _ _ _ _ q202 (Oom.V c.dS) (Int.ofNat 2) (Int.negSucc 0) rfl
       have q204 := Oom.fuse_left _ _ _ _ _ _ q203 (Oom.L c.S) (Int.ofNat 2) (Int.ofNat 1) rfl
       let q205 := Oom.L (c.S ^ 2)
       have q206 := Oom.fuse_cancel _ _ _ _ _ _ q204 q205 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q207 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q208 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.S_eq c))
       have q209 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.V c.dS) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q210 := Oom.fuse_left _ _ _ _ _ _ q209 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 (Oom.L c.S) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q213 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q214 := Oom.fuse_cancel _ _ _ _ _ _ q213 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q216 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS :))
       have q217 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dS)) (Oom.dot (Int.ofNat 1) (Oom.V c.dS) Oom.dotZ)) :) q216
       have q218 := Oom.fuse_pos _ _ _ _ _ _ q215 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q217
       have q219 := Oom.fuse_neg _ _ _ _ _ _ q212 rfl rfl rfl false false q218
       have q220 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.S) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dS)) Oom.dotZ))) :) _ q208 q219
       have q221 := Oom.fuse_cancel _ _ _ _ _ _ q213 (Oom.L c.S) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q222 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q223 := Oom.fuse_pos _ _ _ _ _ _ q222 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q220)
       have q224 := Oom.fuse_neg _ _ _ _ _ _ q207 rfl rfl rfl false false q223
       have q225 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000001)
       have q226 := Oom.fuse_cancel _ _ _ _ _ _ q225 (Oom.V c.dS) (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q227 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000)
       have q228 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q227
       have q229 := Oom.fuse_pos _ _ _ _ _ _ q228 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q105
       have q230 := Oom.fuse_cancel _ _ _ _ _ _ q178 q205 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q232 := Oom.fuse_neg _ _ _ _ _ _ q231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q229
       have q233 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q205 (Oom.dot (Int.ofNat 2) (Oom.L c.S) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
         (Int.negSucc 0) q205 Oom.dotZ))) _ q201 q224 q232
       have q234 := Oom.fuse_cancel _ _ _ _ _ _ q196 q205 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q236 := Oom.fuse_pos _ _ _ _ _ _ q235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q233)
       have q237 := Oom.fuse_left _ _ _ _ _ _ q178 q205 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q238 := Oom.fuse_cancel _ _ _ _ _ _ q237 (Oom.L c.dJ) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q239 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q240 := Oom.fuse_neg _ _ _ _ _ _ q239 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q236
       have q241 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dJ) (Oom.dot (Int.ofNat 1) q205 Oom.dotZ)))) _ q200 q240
       have q242 := Oom.fuse_pos _ _ _ _ _ _ q199 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q13 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
         (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 10 rfl 4 (@Eq.refl Bool true)))) (Oom.FM.Forward.toHolds _ _ q241)
       have q243 := Oom.fuse_neg _ _ _ _ _ _ q195 rfl rfl rfl false false q242
       have q244 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000005)
       have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 (Oom.V c.dS) (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q246 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000004)
       have q247 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.negSucc 4) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q246
       have q248 := Oom.fuse_pos _ _ _ _ _ _ q247 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q105
       have q249 := Oom.fuse_cancel _ _ _ _ _ _ q178 q187 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q250 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.negSucc 4) rfl
       have q251 := Oom.fuse_neg _ _ _ _ _ _ q250 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q248
       have q252 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q191 q243 q251)
       have q253 := Oom.fuse_cancel _ _ _ _ _ _ q196 q187 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
       have q255 := Oom.fuse_pos _ _ _ _ _ _ q254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q252
       have q256 := Oom.fuse_left _ _ _ _ _ _ q178 q187 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q257 := Oom.fuse_cancel _ _ _ _ _ _ q256 (Oom.L c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
       have q259 := Oom.fuse_neg _ _ _ _ _ _ q258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q255
       have q260 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dH) (Oom.dot (Int.ofNat 1) q187 Oom.dotZ)))) _ q185 q259
       have q261 := Oom.fuse_cancel _ _ _ _ _ _ q196 (Oom.L c.dH) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
       have q263 := Oom.fuse_pos _ _ _ _ _ _ q262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q260)
       have q264 := Oom.fuse_left _ _ _ _ _ _ q178 (Oom.L c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 (Oom.L (Nat.clog 2 (2 ^ c.dH)) :) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
       have q267 := Oom.fuse_neg _ _ _ _ _ _ q266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q263
       have q268 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 ^ c.dH))) (Oom.dot (Int.ofNat 1) (Oom.L c.dH) Oom.dotZ))) :) _ q184 q267
       have q269 := Oom.fuse_cancel _ _ _ _ _ _ q196 (Oom.L (Nat.clog 2 (2 ^ c.dH)) :) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q271 := Oom.fuse_pos _ _ _ _ _ _ q270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q268)
       have q272 := Oom.fuse_left _ _ _ _ _ _ q178 (Oom.L (Nat.clog 2 (2 ^ c.dH)) :) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q273 := Oom.fuse_cancel _ _ _ _ _ _ q272 (Oom.L (Nat.clog 2 c.H)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
       have q275 := Oom.fuse_neg _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q271
       have q276 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.H)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (2 ^ c.dH))) Oom.dotZ))) :) _ q183 q275
       have q277 := Oom.fuse_cancel _ _ _ _ _ _ q196 (Oom.L (Nat.clog 2 c.H)) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q278 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
       have q279 := Oom.fuse_pos _ _ _ _ _ _ q278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q276)
       have q280 := Oom.fuse_left _ _ _ _ _ _ q178 (Oom.L (Nat.clog 2 c.H)) (Int.ofNat 1) (Int.ofNat 1) rfl
       let q281 := Oom.L (Nat.clog 2 (c.H / c.p ^ 20))
       have q282 := Oom.fuse_cancel _ _ _ _ _ _ q280 q281 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
       have q284 := Oom.fuse_neg _ _ _ _ _ _ q283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q279
       have q285 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q281 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.H)) Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.div _ _)) q284
       have q286 := Oom.fuse_cancel _ _ _ _ _ _ q196 q281 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
       have q288 := Oom.fuse_pos _ _ _ _ _ _ q287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q285)
       have q289 := Oom.fuse_left _ _ _ _ _ _ q178 q281 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q290 := Oom.fuse_cancel _ _ _ _ _ _ q289 (Oom.L (Nat.clog 2 c.q)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q291 := Oom.fuse_both _ _ _ _ _ _ q290 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
       have q292 := Oom.fuse_neg _ _ _ _ _ _ q291 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q288
       have q293 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.q)) (Oom.dot (Int.ofNat 1) q281 Oom.dotZ)))) _ q182 q292
       have q294 := Oom.fuse_cancel _ _ _ _ _ _ q196 (Oom.L (Nat.clog 2 c.q)) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q295 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
       have q296 := Oom.fuse_pos _ _ _ _ _ _ q295 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q293)
       have q297 := Oom.fuse_neg _ _ _ _ _ _ q181 rfl rfl rfl false false q296
       have q298 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (Nat.card I))) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.q)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
         (Oom.Push.cLog _ _ hi)) q297
       have q299 := Oom.fuse_pos _ _ _ _ _ _ q168 rfl rfl rfl true _ q177 (Oom.FM.Forward.toHolds _ _ q298)
       have q300 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L (Nat.clog 2 (Nat.card I))) (Int.ofNat 1) (Int.ofNat 1) rfl
       let q301 := Oom.L (Nat.clog 2 (Nat.card I) + Nat.clog 2 q2)
       have q302 := Oom.fuse_cancel _ _ _ _ _ _ q300 q301 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q303 := Oom.fuse_both _ _ _ _ _ _ q302 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q304 := Oom.fuse_neg _ _ _ _ _ _ q303 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q299
       have q305 := Oom.eq_le (maxLap c) _ (@Eq.refl ℕ (c.p ^ shield 3000 :))
       have q306 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 3000 :)) _ (shield_eq 3000) (@Eq.refl Bool true)
       have q307 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 3000)
       have q308 := Oom.fuse_right _ _ _ _ _ _ q307 (Oom.V c.dp) (Int.ofNat 3000) (Int.negSucc 0) rfl
       let q309 := Oom.L c.p
       have q310 := Oom.fuse_left _ _ _ _ _ _ q308 q309 (Int.ofNat 3000) (Int.ofNat 1) rfl
       let q311 := Oom.L (c.p ^ shield 3000)
       have q312 := Oom.fuse_cancel _ _ _ _ _ _ q310 q311 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q314 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
       have q315 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.V c.dp) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q316 := Oom.fuse_left _ _ _ _ _ _ q315 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 q309 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q319 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.dp) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q320 := Oom.fuse_cancel _ _ _ _ _ _ q319 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q321 := Oom.fuse_both _ _ _ _ _ _ q320 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q322 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
       have q323 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) (Oom.V c.dp) Oom.dotZ)) :) q322
       have q324 := Oom.fuse_pos _ _ _ _ _ _ q321 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q323
       have q325 := Oom.fuse_neg _ _ _ _ _ _ q318 rfl rfl rfl false false q324
       have q326 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q309 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _ q314 q325
       have q327 := Oom.fuse_cancel _ _ _ _ _ _ q319 q309 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q329 := Oom.fuse_pos _ _ _ _ _ _ q328 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q326)
       have q330 := Oom.fuse_neg _ _ _ _ _ _ q313 rfl rfl rfl false false q329
       have q331 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3000) (Int.ofNat 1)
       have q332 := Oom.fuse_right _ _ _ _ _ _ q331 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 2999999999999999999999999999999999999999) rfl
       have q333 := Oom.fuse_cancel _ _ _ _ _ _ q332 (Oom.V c.dp) (Int.negSucc 2999) (Int.ofNat 1) rfl
       have q334 := Oom.fuse_both _ _ _ _ _ _ q333 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q335 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3000000000000000000000000000000000000000) (Int.ofNat 3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q336 := Oom.fuse_cancel _ _ _ _ _ _ q335 (Oom.V c.dS) (Int.negSucc 2999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q337 := @Eq.refl ℤ (Int.negSucc 3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q338 := Oom.fuse_both _ _ _ _ _ _ q336 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q337
       have q339 := Oom.fuse_pos _ _ _ _ _ _ q338 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q105
       have q340 := Oom.fuse_pos _ _ _ _ _ _ q334 rfl rfl rfl true _ q339 q147
       have q341 := Oom.fuse_cancel _ _ _ _ _ _ q7 q311 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q342 := Oom.fuse_both _ _ _ _ _ _ q341 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q343 := Oom.fuse_neg _ _ _ _ _ _ q342 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q340
       have q344 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q311 (Oom.dot (Int.ofNat 3000) q309 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
         (Int.negSucc 0) q311 Oom.dotZ))) _ q306 q330 q343
       have q345 := Oom.fuse_cancel _ _ _ _ _ _ q14 q311 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q346 := Oom.fuse_both _ _ _ _ _ _ q345 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q347 := Oom.fuse_pos _ _ _ _ _ _ q346 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q344)
       have q348 := Oom.fuse_left _ _ _ _ _ _ q7 q311 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q349 := Oom.fuse_cancel _ _ _ _ _ _ q348 (Oom.L (maxLap c)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q350 := Oom.fuse_both _ _ _ _ _ _ q349 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q351 := Oom.fuse_neg _ _ _ _ _ _ q350 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q347
       have q352 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (maxLap c)) (Oom.dot (Int.ofNat 1) q311 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q305) q351
       have q353 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L (maxLap c)) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q355 := Oom.fuse_pos _ _ _ _ _ _ q354 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q352)
       have q356 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L (maxLap c)) (Int.ofNat 1) (Int.ofNat 1) rfl
       let q357 := Oom.L (Nat.clog 2 q2)
       have q358 := Oom.fuse_cancel _ _ _ _ _ _ q356 q357 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q359 := Oom.fuse_both _ _ _ _ _ _ q358 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q360 := Oom.fuse_neg _ _ _ _ _ _ q359 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q355
       have q361 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q357 (Oom.dot (Int.ofNat 1) (Oom.L (maxLap c)) Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.C.two _))) q360
       have q362 := Oom.fuse_cancel _ _ _ _ _ _ q14 q357 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q363 := Oom.fuse_both _ _ _ _ _ _ q362 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q364 := Oom.fuse_pos _ _ _ _ _ _ q363 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q361)
       have q365 := Oom.fuse_left _ _ _ _ _ _ q7 q357 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q366 := Oom.fuse_cancel _ _ _ _ _ _ q365 q301 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q368 := Oom.fuse_neg _ _ _ _ _ _ q367 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q364
       have q369 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q301 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (Nat.card I))) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
         (Oom.dot (Int.negSucc 0) q301 (Oom.dot (Int.ofNat 1) q357 Oom.dotZ)))) _ (And.left (Oom.Laws.L_add_up _ _ _ q164)) q304 q368
       have q370 := Oom.fuse_cancel _ _ _ _ _ _ q14 q301 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q371 := Oom.fuse_both _ _ _ _ _ _ q370 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
       have q372 := Oom.fuse_pos _ _ _ _ _ _ q371 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q369)
       have q373 := Oom.fuse_left _ _ _ _ _ _ q7 q301 (Int.ofNat 1) (Int.ofNat 1) rfl
       let q374 := Oom.L q18
       have q375 := Oom.fuse_cancel _ _ _ _ _ _ q373 q374 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q376 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q377 := Oom.fuse_neg _ _ _ _ _ _ q376 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q372
       have q378 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q374 (Oom.dot (Int.ofNat 1) q301 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q18 _ (@Oom.C.mul _ q2)) q377
       have q379 := Oom.fuse_cancel _ _ _ _ _ _ q14 q374 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q380 := Oom.fuse_both _ _ _ _ _ _ q379 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
       have q381 := Oom.fuse_pos _ _ _ _ _ _ q380 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q378)
       have q382 := Oom.fuse_left _ _ _ _ _ _ q7 q374 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q383 := Oom.fuse_cancel _ _ _ _ _ _ q382 q160 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q384 := Oom.fuse_both _ _ _ _ _ _ q383 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q385 := Oom.fuse_neg _ _ _ _ _ _ q384 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q381
       have q386 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q160 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
         (Int.negSucc 0) q160 (Oom.dot (Int.ofNat 1) q374 Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q19)) q163 q385
       have q387 := Oom.fuse_cancel _ _ _ _ _ _ q14 q160 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q388 := Oom.fuse_both _ _ _ _ _ _ q387 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
       have q389 := Oom.fuse_pos _ _ _ _ _ _ q388 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q386)
       have q390 := Oom.fuse_left _ _ _ _ _ _ q7 q160 (Int.ofNat 1) (Int.ofNat 1) rfl
       let q391 := Oom.L (q19 + 1)
       have q392 := Oom.fuse_cancel _ _ _ _ _ _ q390 q391 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q394 := Oom.fuse_neg _ _ _ _ _ _ q393 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q389
       have q395 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.V c.dp) (Int.negSucc 2999) (Int.negSucc 2999) rfl
       have q396 := Oom.fuse_cancel _ _ _ _ _ _ q395 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q397 := Oom.fuse_both _ _ _ _ _ _ q396 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q398 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
       have q399 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q398
       have q400 := Oom.fuse_pos _ _ _ _ _ _ q397 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q340 q399
       have q401 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q402 := Oom.fuse_cancel _ _ _ _ _ _ q401 q391 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q403 := Oom.fuse_both _ _ _ _ _ _ q402 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q404 := Oom.fuse_neg _ _ _ _ _ _ q403 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q400
       have q405 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q391 (Oom.dot (Int.ofNat 1) q160 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q391
         (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q20 q394 q404
       have q406 := Oom.fuse_cancel _ _ _ _ _ _ q14 q391 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q407 := Oom.fuse_both _ _ _ _ _ _ q406 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
       have q408 := Oom.fuse_pos _ _ _ _ _ _ q407 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q405)
       have q409 := Oom.fuse_left _ _ _ _ _ _ q7 q391 (Int.ofNat 1) (Int.ofNat 1) rfl
       let q410 := Oom.L q8
       have q411 := Oom.fuse_cancel _ _ _ _ _ _ q409 q410 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q412 := Oom.fuse_both _ _ _ _ _ _ q411 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
       have q413 := Oom.fuse_neg _ _ _ _ _ _ q412 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q408
       have q414 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q410 (Oom.dot (Int.ofNat 1) q391 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q8 _ (@Oom.C.add _ _)) q413
       have q415 := Oom.fuse_cancel _ _ _ _ _ _ q14 q410 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
       have q417 := Oom.fuse_pos _ _ _ _ _ _ q416 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q414)
       have q418 := Oom.fuse_left _ _ _ _ _ _ q7 q410 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
       have q421 := Oom.fuse_neg _ _ _ _ _ _ q420 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q417
       have q422 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ card_sign))
       have q423 := Oom.C.num _ _ (@Eq.refl ℕ 3) 2 (@Eq.refl Bool true) (@Eq.refl Bool true)
       have q424 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q425 := Oom.fuse_cancel _ _ _ _ _ _ q424 (Oom.L (Nat.clog 2 3)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q426 := Oom.fuse_both _ _ _ _ _ _ q425 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q427 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q428 := Oom.fuse_both _ _ _ _ _ _ q427 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
       have q429 := Oom.fuse_pos _ _ _ _ _ _ q428 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)))
       have q430 := Oom.fuse_neg _ _ _ _ _ _ q426 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q429
       have q431 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 3)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q423)) q430
       have q432 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (Nat.clog 2 3)) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q433 := Oom.fuse_both _ _ _ _ _ _ q432 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
       have q434 := Oom.fuse_pos _ _ _ _ _ _ q433 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q431)
       have q435 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L (Nat.clog 2 3)) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q436 := Oom.fuse_cancel _ _ _ _ _ _ q435 (Oom.L (Nat.clog 2 (Nat.card SignType))) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q437 := Oom.fuse_both _ _ _ _ _ _ q436 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q438 := Oom.fuse_neg _ _ _ _ _ _ q437 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q434
       have q439 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (Nat.card SignType))) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 3)) Oom.dotZ)))) _ q422 q438
       have q440 := Oom.fuse_cancel _ _ _ _ _ _ q395 (Oom.L (Nat.clog 2 (Nat.card SignType))) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q441 := Oom.fuse_both _ _ _ _ _ _ q440 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q442 := Oom.fuse_pos _ _ _ _ _ _ q441 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q340 (Oom.FM.Forward.toHolds _ _ q439)
       have q443 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L (Nat.clog 2 (Nat.card SignType))) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q444 := Oom.fuse_cancel _ _ _ _ _ _ q443 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q445 := Oom.fuse_both _ _ _ _ _ _ q444 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
       have q446 := Oom.fuse_neg _ _ _ _ _ _ q445 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q442
       have q447 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q9 (Oom.dot (Int.ofNat 1) q410 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q9
         (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (Nat.card SignType))) Oom.dotZ)))) _ (And.left q17) q421 q446
       have q448 := Oom.fuse_pos _ _ _ _ _ _ q16 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q447)
       have q449 := Oom.fuse_neg _ _ _ _ _ _ q12 rfl rfl rfl false false q448
       have q450 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1096) (Int.ofNat 1)
       have q451 := Oom.fuse_right _ _ _ _ _ _ q450 (Oom.V c.dS) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1095999999999999999999999999999999999999) rfl
       have q452 := Oom.fuse_cancel _ _ _ _ _ _ q451 (Oom.V c.dp) (Int.negSucc 1095) (Int.ofNat 1) rfl
       have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
       have q454 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1096000000000000000000000000000000000000) (Int.ofNat 1095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997)
       have q455 := Oom.fuse_cancel _ _ _ _ _ _ q454 (Oom.V c.dS) (Int.negSucc 1095999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q456 := @Eq.refl ℤ (Int.negSucc 1095999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999996)
       have q457 := Oom.fuse_both _ _ _ _ _ _ q455 Oom.dotU (Int.ofNat 3) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q456
       have q458 := Oom.fuse_pos _ _ _ _ _ _ q457 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q105
       have q459 := Oom.fuse_pos _ _ _ _ _ _ q453 rfl rfl rfl true _ q458 q147
       have q463 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.V c.dp) (Int.negSucc 4095) (Int.ofNat 4096) rfl
       have q464 := Oom.fuse_left _ _ _ _ _ _ q463 (Oom.L (Scale.stateBits c)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q465 := Oom.fuse_cancel _ _ _ _ _ _ q464 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       let q468 := Oom.L (c.p ^ shield 4096)
       have q469 := Oom.eq_le _ (Scale.stateBits c) (@Eq.refl ℕ (c.p ^ shield 4096 :))
       have q471 := fun (q467 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Scale.stateBits c)) (Oom.dot (Int.negSucc 0) q468 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q469 (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q468 _ _ _ rfl) q467)
       have q472 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 4096 :)) _ (shield_eq 4096) (@Eq.refl Bool true)
       have q473 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4096)
       have q474 := Oom.fuse_right _ _ _ _ _ _ q473 (Oom.V c.dp) (Int.negSucc 4095) (Int.ofNat 1) rfl
       have q475 := Oom.fuse_left _ _ _ _ _ _ q474 q309 (Int.negSucc 4095) (Int.negSucc 0) rfl
       have q476 := Oom.fuse_cancel _ _ _ _ _ _ q475 q468 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q477 := Oom.fuse_both _ _ _ _ _ _ q476 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q480 := fun (q478 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q309 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c)))
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q309 _ _ rfl) q478)
       have q481 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.V c.dp) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q482 := Oom.fuse_left _ _ _ _ _ _ q481 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q483 := Oom.fuse_cancel _ _ _ _ _ _ q482 q309 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q484 := Oom.fuse_both _ _ _ _ _ _ q483 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q485 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.dp) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q486 := Oom.fuse_cancel _ _ _ _ _ _ q485 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q487 := Oom.fuse_both _ _ _ _ _ _ q486 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q488 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
       have q489 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) (Oom.V c.dp) Oom.dotZ)) :) q488
       have q490 := Oom.fuse_pos _ _ _ _ _ _ q487 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q489
       have q491 := Oom.fuse_neg _ _ _ _ _ _ q484 rfl rfl rfl false false q490
       have q492 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q480 q491)
       have q493 := Oom.fuse_cancel _ _ _ _ _ _ q485 q309 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q494 := Oom.fuse_both _ _ _ _ _ _ q493 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q495 := Oom.fuse_pos _ _ _ _ _ _ q494 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q492
       have q496 := Oom.fuse_neg _ _ _ _ _ _ q477 rfl rfl rfl false false q495
       have q497 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q468 (Oom.dot (Int.negSucc 4095) q309 Oom.dotZ)))) _ q472 q496
       have q498 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.dp) (Int.ofNat 4096) (Int.negSucc 4095) rfl
       have q499 := Oom.fuse_cancel _ _ _ _ _ _ q498 q468 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q500 := Oom.fuse_both _ _ _ _ _ _ q499 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q501 := Oom.fuse_pos _ _ _ _ _ _ q500 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q497)
       have q502 := Oom.fuse_left _ _ _ _ _ _ q463 q468 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q503 := Oom.fuse_cancel _ _ _ _ _ _ q502 (Oom.L (Scale.stateBits c)) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q504 := Oom.fuse_both _ _ _ _ _ _ q503 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q505 := Oom.fuse_neg _ _ _ _ _ _ q504 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q501
       have q506 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q471 q505)
       have q507 := Oom.fuse_cancel _ _ _ _ _ _ q498 (Oom.L (Scale.stateBits c)) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q508 := Oom.fuse_both _ _ _ _ _ _ q507 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q509 := Oom.fuse_pos _ _ _ _ _ _ q508 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q506
       have q510 := Oom.fuse_neg _ _ _ _ _ _ q466 rfl rfl rfl true true q509
       have q512 := Oom.fuse_both _ _ _ _ _ _ q13 (Oom.V c.dp) (Int.ofNat 3000) (Int.negSucc 4095) (Int.negSucc 1095) rfl
       have q513 := Oom.fuse_cancel _ _ _ _ _ _ q512 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q514 := Oom.fuse_both _ _ _ _ _ _ q513 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
       have q517 := fun (q1 : Nat.lt (Scale.stateBits c) q4) => have q462 := (fun (q460 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) (Oom.L (Scale.stateBits c)) Oom.dotZ)))) => And.left
         (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q5 _ _ rfl) q460) :); have q511 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q462 q510) :); have q515 := (Oom.fuse_pos _ _ _ _ _ _ q514
         (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q459 q511 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 (Oom.dot (Int.ofNat 1) q9 Oom.dotZ)))) _
                                                                                                 (@Oom.Laws.L_leRow q4 _ (@Oom.C.mul q3 _)) q449 q515 :)
       exact Nat.le_of_not_gt q517))
  exact ⟨p, fun ar x h1 h2 => by rw [hp _ _ h1 h2]; simp⟩

end OAI.NumberTheory.HeckeWeil.Flats.Press
