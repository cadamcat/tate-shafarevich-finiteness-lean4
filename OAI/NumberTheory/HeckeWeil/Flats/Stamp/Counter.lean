-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Fuel

/-!
# Checking global charges
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open scoped Classical

namespace Engine

variable (E : Engine)


/-- Scaled amount net of counters. -/
def cash (k : E.Code) : ℤ :=
  (∑ a, ((k.width a).val : ℤ) * E.M.coin a) -
    ((E.M.denom * E.N * (k.lo.val + k.hi.val) : ℕ) : ℤ)

lemma cash_le (k : E.Code) :
    (E.cash k : ℝ) ≤ E.M.denom * E.T.reserve ↔
    charges E.M k ≤ E.T.reserve + E.N * (k.lo.val + (k.hi.val : ℝ)) := by
  have pos : (0 : ℝ) < E.M.denom := by exact_mod_cast E.M.denom_pos
  unfold cash charges
  push_cast
  rw [sub_le_iff_le_add, mul_assoc, ← mul_add,
    ← mul_le_mul_iff_right₀ pos (b := ∑ a, ((k.width a).val : ℝ) * (E.M.cost a : ℝ)),
    Finset.mul_sum]
  simp only [Market.coin_eq, mul_left_comm]

/-- Amount with a bound. -/
def amount (k : E.Code) : Signed (E.X * E.Y ^ 5) :=
  ⟨E.cash k, by unfold cash; (set_option backward.isDefEq.respectTransparency false in
                              let q2 := Y E ^ 5
                              let q3 := E.toJob
                              let q4 := q3.M
                              let q5 := E.w + 1
                              let q6 := ∑ a, Nat.cast (k.width a).val * Market.coin q4 a
                              let q7 := Market.denom q4 * q3.N
                              let q8 := q7 * (k.lo.val + k.hi.val)
                              let q9 : ℤ := Nat.cast q8
                              let q10 := Int.natAbs (q6 - q9)
                              have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                              let q12 := Oom.L (Y E)
                              have q13 := Oom.fuse_right _ _ _ _ _ _ q11 q12 (Int.ofNat 2) (Int.negSucc 1) rfl
                              let q14 := Oom.L (X E)
                              have q15 := Oom.fuse_right _ _ _ _ _ _ q13 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                              let q16 := Int.natAbs q6
                              let q17 := Int.natAbs q9
                              let q18 := Oom.L (q16 + q17)
                              have q19 := Oom.fuse_left _ _ _ _ _ _ q15 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
                              let q20 := Oom.L q10
                              have q21 := Oom.fuse_cancel _ _ _ _ _ _ q19 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q22 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) rfl
                              have q23 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                              have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q12 (Int.negSucc 1) (Int.ofNat 2) rfl
                              have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 q18 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                              let q29 := Nat.card q4.A
                              let q30 := peak fun i => Int.natAbs (Nat.cast (k.width i).val * Market.coin q4 i)
                              let q31 := Oom.L (q29 * q30)
                              let q32 := Oom.L q30
                              have q35 := fun (q28 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q31 (Oom.dot (Int.ofNat 1) q32 (Oom.dot (Int.ofNat 1) (Oom.L q29) Oom.dotZ))))) (q33 : Oom.Miss false (Oom.dot
                                (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q31 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q29 q30 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q31 _ _ _
                                (@Oom.Order.step _ _ _ q32 _ _ rfl) rfl) q28) q33
                              have q36 := Oom.fuse_left _ _ _ _ _ _ q15 (Oom.L q29) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q37 := Oom.fuse_left _ _ _ _ _ _ q36 q32 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q40 := Oom.fuse_both _ _ _ _ _ _ q23 q12 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q42 := Oom.fuse_left _ _ _ _ _ _ q41 (Oom.L q29) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q43 := Oom.fuse_cancel _ _ _ _ _ _ q42 q32 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                              have q45 := Oom.fuse_right _ _ _ _ _ _ q11 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q46 := Oom.fuse_left _ _ _ _ _ _ q45 (Oom.L (Job.base q3)) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 (Oom.L q29) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q49 := Oom.fuse_cancel _ _ _ _ _ _ q23 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (Job.base q3)) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q52 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Job.base q3)) (Oom.dot (Int.ofNat 1) q12 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (cover E))
                              have q53 := Oom.fuse_pos _ _ _ _ _ _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q52
                              have q54 := Oom.fuse_neg _ _ _ _ _ _ q48 rfl rfl rfl false false q53
                              let q55 := Oom.dot (Int.ofNat 1) (Oom.L (Job.base q3)) Oom.dotZ
                              have q56 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q29) q55))) _ (Oom.Laws.L_leRow _ _ (baseA E)) q54
                              have q57 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L q29) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q59 := Oom.fuse_pos _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q56)
                              have q65 := fun (q60 : q4.A) => have q61 := (Oom.eq_le _ _ (Int.natAbs_natCast ((k.width q60).val)) :); have q62 := (Nat.le_trans (Nat.le_of_lt (@Oom.fin_lt q5 (k.width q60))) (Nat.le_refl q5) :);
                                have q63 := (Nat.le_trans (baseCoin E q60) (Nat.le_refl (Job.base q3)) :); (Nat.le_trans (@Oom.eq_le _ _ (@Int.natAbs_mul _ _)) (Oom.Push.mul _ _ _ _ (Nat.le_trans q61 q62) q63) :)
                              have q66 := Oom.fuse_right _ _ _ _ _ _ q45 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                              let q67 := Oom.L (q5 * Job.base q3)
                              have q68 := Oom.fuse_left _ _ _ _ _ _ q66 q67 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q69 := Oom.fuse_cancel _ _ _ _ _ _ q68 q32 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q71 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q5 * Job.base q3))
                              let q72 := Oom.L q5
                              have q73 := Oom.fuse_left _ _ _ _ _ _ q66 (Oom.L (Job.base q3)) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q74 := Oom.fuse_left _ _ _ _ _ _ q73 q72 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 q67 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q77 := Oom.fuse_left _ _ _ _ _ _ q23 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q79 := Oom.fuse_left _ _ _ _ _ _ q78 (Oom.L (Job.base q3)) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q80 := Oom.fuse_cancel _ _ _ _ _ _ q79 q72 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                              have q82 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
                              have q83 := Oom.fuse_right _ _ _ _ _ _ q11 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q84 := Oom.fuse_left _ _ _ _ _ _ q83 (Oom.L E.w) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q72 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q87 := Oom.fuse_cancel _ _ _ _ _ _ q23 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 (Oom.L E.w) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q90 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L E.w) (Oom.dot (Int.ofNat 1) q14 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (hw E))
                              have q91 := Oom.fuse_pos _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q90
                              have q92 := Oom.fuse_neg _ _ _ _ _ _ q86 rfl rfl rfl false false q91
                              have q93 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 500)
                              have q94 := Oom.fuse_cancel _ _ _ _ _ _ q93 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                              have q98 := fun (q96 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 500)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (power E)
                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q12 _ _ rfl) q96)
                              have q99 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 500 :))
                              have q100 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 499) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 500)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 500)))
                              have q101 := Oom.fuse_cancel _ _ _ _ _ _ q23 (Oom.V (shield 500)) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
                              have q103 := Oom.fuse_pos _ _ _ _ _ _ q102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q100
                              have q104 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V (shield 500)) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 (Oom.L (2 ^ shield 500) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
                              have q107 := Oom.fuse_neg _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q103
                              have q108 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 500)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 500)) Oom.dotZ))) :) _ q99 q107
                              have q109 := Oom.fuse_cancel _ _ _ _ _ _ q23 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
                              have q111 := Oom.fuse_pos _ _ _ _ _ _ q110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q108)
                              have q112 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q113 := Oom.fuse_cancel _ _ _ _ _ _ q112 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
                              have q115 := Oom.fuse_neg _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q111
                              have q116 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q98 q115)
                              have q117 := Oom.fuse_pos _ _ _ _ _ _ q95 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q116
                              have q120 := fun (q118 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q14 (Oom.dot (Int.negSucc 0) q12 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (higher E) (@Oom.Order.restore _ _ _ _
                                (@Oom.Order.step _ _ q12 q14 _ _ rfl) q118)
                              have q121 := Oom.fuse_right _ _ _ _ _ _ q23 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q122 := Oom.fuse_cancel _ _ _ _ _ _ q121 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q124 := Oom.fuse_pos _ _ _ _ _ _ q123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q117 (Oom.FM.Forward.toHolds _ _ q120)
                              have q125 := Oom.fuse_left _ _ _ _ _ _ q23 q14 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q126 := Oom.fuse_cancel _ _ _ _ _ _ q125 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q128 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                              have q129 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q128
                              have q130 := Oom.fuse_pos _ _ _ _ _ _ q127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q124 q129
                              have q131 := Oom.fuse_left _ _ _ _ _ _ q83 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q132 := Oom.fuse_cancel _ _ _ _ _ _ q131 q72 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q133 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q134 := Oom.fuse_neg _ _ _ _ _ _ q133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q130
                              have q135 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q72 (Oom.dot (Int.ofNat 1) (Oom.L E.w) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                (Oom.dot (Int.negSucc 0) q72 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q82 q92 q134
                              have q136 := Oom.fuse_pos _ _ _ _ _ _ q81 rfl rfl rfl true _ q53 (Oom.FM.Forward.toHolds _ _ q135)
                              have q137 := Oom.fuse_neg _ _ _ _ _ _ q76 rfl rfl rfl false false q136
                              have q138 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                              have q139 := Oom.fuse_both _ _ _ _ _ _ q138 q12 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q142 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 501)
                              have q143 := Oom.fuse_cancel _ _ _ _ _ _ q142 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                              have q145 := Oom.fuse_pos _ _ _ _ _ _ q144 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q116
                              have q146 := Oom.fuse_pos _ _ _ _ _ _ q141 rfl rfl rfl true _ q145 (Oom.FM.Forward.toHolds _ _ q120)
                              have q147 := Oom.fuse_cancel _ _ _ _ _ _ q66 q67 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                              have q149 := Oom.fuse_neg _ _ _ _ _ _ q148 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q146
                              have q150 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q67 (Oom.dot (Int.ofNat 1) q72 q55)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                (Int.negSucc 0) q67 Oom.dotZ))) _ (And.left q71) q137 q149
                              have q151 := Oom.fuse_cancel _ _ _ _ _ _ q49 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q152 := Oom.fuse_cancel _ _ _ _ _ _ q151 q67 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q153 := Oom.fuse_both _ _ _ _ _ _ q152 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q154 := Oom.fuse_pos _ _ _ _ _ _ q153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q150)
                              have q155 := Oom.fuse_neg _ _ _ _ _ _ q70 rfl rfl rfl false false q154
                              have q156 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 (Oom.dot (Int.ofNat 1) q67 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q65)) q155
                              have q157 := Oom.fuse_pos _ _ _ _ _ _ q44 rfl rfl rfl true _ q59 (Oom.FM.Forward.toHolds _ _ q156)
                              have q158 := Oom.fuse_neg _ _ _ _ _ _ q39 rfl rfl rfl false false q157
                              have q159 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1502)
                              have q160 := Oom.fuse_cancel _ _ _ _ _ _ q159 q12 (Int.negSucc 2) (Int.ofNat 1) rfl
                              have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.negSucc 1) (Int.negSucc 499) (Int.negSucc 0) rfl
                              have q162 := Oom.fuse_pos _ _ _ _ _ _ q161 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q116
                              have q163 := Oom.fuse_both _ _ _ _ _ _ q23 q12 (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 2) rfl
                              have q164 := Oom.fuse_cancel _ _ _ _ _ _ q163 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                              have q166 := Oom.fuse_pos _ _ _ _ _ _ q165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q162 (Oom.FM.Forward.toHolds _ _ q120)
                              have q167 := Oom.fuse_cancel _ _ _ _ _ _ q15 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                              have q169 := Oom.fuse_neg _ _ _ _ _ _ q168 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q166
                              have q170 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q35 q158 q169)
                              have q171 := Oom.fuse_cancel _ _ _ _ _ _ q25 q31 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q173 := Oom.fuse_pos _ _ _ _ _ _ q172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q170
                              let q174 := Oom.L (∑ i, Int.natAbs (Nat.cast (k.width i).val * Market.coin q4 i))
                              have q175 := Oom.fuse_left _ _ _ _ _ _ q15 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q176 := Oom.fuse_cancel _ _ _ _ _ _ q175 q174 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q178 := Oom.fuse_neg _ _ _ _ _ _ q177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q173
                              have q179 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q174 (Oom.dot (Int.ofNat 1) q31 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.sum_bound _ _ _)) q178
                              have q180 := Oom.fuse_cancel _ _ _ _ _ _ q25 q174 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q182 := Oom.fuse_pos _ _ _ _ _ _ q181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q179)
                              let q183 := Oom.L q16
                              have q184 := Oom.fuse_left _ _ _ _ _ _ q15 q174 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q185 := Oom.fuse_cancel _ _ _ _ _ _ q184 q183 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q187 := Oom.fuse_neg _ _ _ _ _ _ q186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q182
                              have q188 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q183 (Oom.dot (Int.ofNat 1) q174 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q16 _ (@Cost.sum_abs _ _ _)) q187
                              have q189 := Oom.fuse_cancel _ _ _ _ _ _ q25 q183 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q190 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q191 := Oom.fuse_pos _ _ _ _ _ _ q190 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q188)
                              have q192 := Oom.fuse_left _ _ _ _ _ _ q15 q183 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q193 := Oom.fuse_cancel _ _ _ _ _ _ q192 q18 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                              have q195 := Oom.fuse_neg _ _ _ _ _ _ q194 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false true q191
                              have q196 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Int.natAbs_natCast q8))
                              let q198 := Oom.L q8
                              let q199 := Oom.L (k.lo.val + k.hi.val)
                              let q200 := Oom.L q7
                              have q203 := fun (q197 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q198 (Oom.dot (Int.ofNat 1) q199 (Oom.dot (Int.ofNat 1) q200 Oom.dotZ))))) (q201 : Oom.Miss false (Oom.dot
                                (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q198 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q8)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q198 _ _ _
                                (@Oom.Order.step _ _ q200 q199 _ _ rfl) rfl) q197) q201
                              have q204 := Oom.fuse_left _ _ _ _ _ _ q15 q200 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q205 := Oom.fuse_left _ _ _ _ _ _ q204 q199 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                              have q206 := Oom.fuse_cancel _ _ _ _ _ _ q205 q198 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q207 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                              have q208 := Oom.fuse_left _ _ _ _ _ _ q23 q12 (Int.negSucc 1) (Int.negSucc 1) rfl
                              have q209 := Oom.fuse_cancel _ _ _ _ _ _ q208 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q210 := Oom.fuse_left _ _ _ _ _ _ q209 q200 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 q199 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                              have q216 := fun (q213 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q200 (Oom.dot (Int.ofNat 1) (Oom.L q3.N) (Oom.dot (Int.ofNat 1) (Oom.L (Market.denom q4)) Oom.dotZ)))))
                                (q214 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q200 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q7)) (@Oom.Order.restore _ _ _ _
                                (@Oom.Order.ins _ q200 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q213) q214
                              have q217 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L (Market.denom q4)) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q218 := Oom.fuse_left _ _ _ _ _ _ q217 (Oom.L q3.N) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q219 := Oom.fuse_cancel _ _ _ _ _ _ q218 q200 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q221 := Oom.fuse_cancel _ _ _ _ _ _ q46 (Oom.L (Market.denom q4)) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q222 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q223 := Oom.fuse_neg _ _ _ _ _ _ q222 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q53
                              have q224 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Market.denom q4)) q55))) _ (Oom.Laws.L_leRow _ _ (basedenom E)) q223
                              have q225 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (Market.denom q4)) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q226 := Oom.fuse_both _ _ _ _ _ _ q225 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q227 := Oom.fuse_pos _ _ _ _ _ _ q226 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q224)
                              have q228 := Oom.fuse_cancel _ _ _ _ _ _ q46 (Oom.L q3.N) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q230 := Oom.fuse_neg _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q53
                              have q231 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3.N) q55))) _ (Oom.Laws.L_leRow _ _ (baseN E)) q230
                              have q232 := Oom.fuse_left _ _ _ _ _ _ q40 (Oom.L (Market.denom q4)) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q233 := Oom.fuse_cancel _ _ _ _ _ _ q232 (Oom.L q3.N) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q235 := Oom.fuse_pos _ _ _ _ _ _ q234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q227 (Oom.FM.Forward.toHolds _ _ q231)
                              have q236 := Oom.fuse_neg _ _ _ _ _ _ q220 rfl rfl rfl false false q235
                              have q237 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1001)
                              have q238 := Oom.fuse_cancel _ _ _ _ _ _ q237 q12 (Int.negSucc 1) (Int.ofNat 1) rfl
                              have q239 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                              have q240 := Oom.fuse_pos _ _ _ _ _ _ q239 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q116
                              have q241 := Oom.fuse_cancel _ _ _ _ _ _ q13 q200 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q243 := Oom.fuse_neg _ _ _ _ _ _ q242 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q240
                              have q244 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q216 q236 q243)
                              have q245 := Oom.fuse_cancel _ _ _ _ _ _ q24 q200 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q247 := Oom.fuse_pos _ _ _ _ _ _ q246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q244
                              have q248 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (k.lo.val + k.hi.val))
                              have q249 := Oom.Laws.L_ltRow _ _ (@Oom.fin_lt (E.b + 1) k.lo)
                              have q250 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (E.b + 1)))
                              have q251 := Oom.fuse_cancel _ _ _ _ _ _ q87 (Oom.L E.b) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q253 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L E.b) (Oom.dot (Int.ofNat 1) q14 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (hb E))
                              have q254 := Oom.fuse_pos _ _ _ _ _ _ q252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q253
                              have q255 := Oom.fuse_left _ _ _ _ _ _ q83 (Oom.L E.b) (Int.ofNat 1) (Int.ofNat 1) rfl
                              let q256 := Oom.L (E.b + 1)
                              have q257 := Oom.fuse_cancel _ _ _ _ _ _ q255 q256 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q259 := Oom.fuse_neg _ _ _ _ _ _ q258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q254
                              have q260 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q256 (Oom.dot (Int.ofNat 1) (Oom.L E.b) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                (Oom.dot (Int.negSucc 0) q256 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q250 q259 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q131 q256 _ _ (@Eq.refl ℤ
                                (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q130)
                              have q261 := Oom.fuse_cancel _ _ _ _ _ _ q87 q256 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                              have q263 := Oom.fuse_pos _ _ _ _ _ _ q262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q260)
                              have q264 := Oom.fuse_left _ _ _ _ _ _ q83 q256 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 (Oom.L k.lo.val) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q267 := Oom.fuse_neg _ _ _ _ _ _ q266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q263
                              let q268 := Oom.dot (Int.ofNat 1) q256 Oom.dotZ
                              have q269 := Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L k.lo.val) q268))) _ (And.left q249) q267
                              have q270 := Oom.fuse_cancel _ _ _ _ _ _ q87 (Oom.L k.lo.val) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                              have q272 := Oom.fuse_pos _ _ _ _ _ _ q271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q269)
                              have q273 := Oom.fuse_left _ _ _ _ _ _ q83 (Oom.L k.lo.val) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q274 := Oom.fuse_cancel _ _ _ _ _ _ q273 q199 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q275 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q276 := Oom.fuse_neg _ _ _ _ _ _ q275 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false true q272
                              have q277 := Oom.Laws.L_ltRow _ _ (@Oom.fin_lt (E.b + 1) k.hi)
                              have q278 := Oom.fuse_cancel _ _ _ _ _ _ q264 (Oom.L k.hi.val) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q280 := Oom.fuse_neg _ _ _ _ _ _ q279 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q263
                              have q281 := Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L k.hi.val) q268))) _ (And.left q277) q280
                              have q282 := Oom.fuse_cancel _ _ _ _ _ _ q87 (Oom.L k.hi.val) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                              have q284 := Oom.fuse_pos _ _ _ _ _ _ q283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q281)
                              have q285 := Oom.fuse_left _ _ _ _ _ _ q83 (Oom.L k.hi.val) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q286 := Oom.fuse_cancel _ _ _ _ _ _ q285 q199 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                              have q288 := Oom.fuse_neg _ _ _ _ _ _ q287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false true q284
                              have q289 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q199 (Oom.dot (Int.ofNat 1) (Oom.L k.lo.val) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q199 (Oom.dot (Int.ofNat 1) (Oom.L k.hi.val) Oom.dotZ)))) _ (And.left q248) q276 q288
                              have q290 := Oom.fuse_pos _ _ _ _ _ _ q212 rfl rfl rfl false _ q247 (Oom.FM.Forward.toHolds _ _ q289)
                              have q291 := Oom.fuse_neg _ _ _ _ _ _ q207 rfl rfl rfl false true q290
                              have q292 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
                              have q293 := Oom.fuse_both _ _ _ _ _ _ q292 q12 (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q294 := Oom.fuse_cancel _ _ _ _ _ _ q293 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q295 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q296 := Oom.fuse_pos _ _ _ _ _ _ q144 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q116
                              have q297 := Oom.fuse_pos _ _ _ _ _ _ q295 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q296 (Oom.FM.Forward.toHolds _ _ q120)
                              have q298 := Oom.fuse_cancel _ _ _ _ _ _ q15 q198 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                              have q300 := Oom.fuse_neg _ _ _ _ _ _ q299 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false true q297
                              have q301 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q203 q291 q300)
                              have q302 := Oom.fuse_cancel _ _ _ _ _ _ q25 q198 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q303 := Oom.fuse_both _ _ _ _ _ _ q302 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q304 := Oom.fuse_pos _ _ _ _ _ _ q303 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero q301
                              let q305 := Oom.L q17
                              have q306 := Oom.fuse_left _ _ _ _ _ _ q15 q198 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q307 := Oom.fuse_cancel _ _ _ _ _ _ q306 q305 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                              have q309 := Oom.fuse_neg _ _ _ _ _ _ q308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false true q304
                              have q310 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q305 (Oom.dot (Int.ofNat 1) q198 Oom.dotZ)))) _ q196 q309
                              have q311 := Oom.fuse_cancel _ _ _ _ _ _ q25 q305 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q312 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q313 := Oom.fuse_pos _ _ _ _ _ _ q312 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q310)
                              have q314 := Oom.fuse_left _ _ _ _ _ _ q15 q305 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q315 := Oom.fuse_cancel _ _ _ _ _ _ q314 q18 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q316 := Oom.fuse_both _ _ _ _ _ _ q315 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                              have q317 := Oom.fuse_neg _ _ _ _ _ _ q316 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false true q313
                              have q318 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q18 (Oom.dot (Int.ofNat 1) q183 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                (Int.negSucc 0) q18 (Oom.dot (Int.ofNat 1) q305 Oom.dotZ)))) _ (And.left (@Oom.Laws.L_add_up q16 q17 _ rfl)) q195 q317
                              have q319 := Oom.fuse_pos _ _ _ _ _ _ q27 rfl rfl rfl false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q318)
                              have q320 := Oom.fuse_neg _ _ _ _ _ _ q22 rfl rfl rfl false true q319
                              have q321 := Oom.fuse_both _ _ _ _ _ _ q292 q12 (Int.ofNat 2) (Int.negSucc 4) (Int.negSucc 0) rfl
                              have q322 := Oom.fuse_cancel _ _ _ _ _ _ q321 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 3))
                              have q325 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 499)
                              have q326 := Oom.fuse_cancel _ _ _ _ _ _ q325 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q327 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.ofNat 1) (Int.negSucc 499) (Int.negSucc 0) rfl
                              have q328 := Oom.fuse_pos _ _ _ _ _ _ q327 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q116
                              let q330 := Oom.L (X E * q2)
                              have q333 := Oom.fuse_right _ _ _ _ _ _ q11 q12 (Int.negSucc 4) (Int.ofNat 5) rfl
                              have q334 := Oom.fuse_right _ _ _ _ _ _ q333 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q335 := Oom.fuse_left _ _ _ _ _ _ q334 q330 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q336 := Oom.fuse_cancel _ _ _ _ _ _ q335 q20 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q337 := Oom.fuse_both _ _ _ _ _ _ q336 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q338 := Oom.fuse_cancel _ _ _ _ _ _ q23 q12 (Int.ofNat 5) (Int.negSucc 4) rfl
                              have q339 := Oom.fuse_cancel _ _ _ _ _ _ q338 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q340 := Oom.fuse_cancel _ _ _ _ _ _ q339 q330 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q346 := fun (q342 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q330 (Oom.dot (Int.negSucc 0) (Oom.L q2) (Oom.dot (Int.negSucc 0) q14 Oom.dotZ))))) (q343 : Oom.Miss false (Oom.dot
                                (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q14 Oom.dotZ))) (q344 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q330 _ _ _ (@Oom.Order.step _ _ q14 _ _ _ rfl) rfl) q342) q343 q344
                              have q347 := Oom.fuse_cancel _ _ _ _ _ _ q333 q14 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q348 := Oom.fuse_left _ _ _ _ _ _ q347 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q349 := Oom.fuse_cancel _ _ _ _ _ _ q348 q330 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q350 := Oom.fuse_both _ _ _ _ _ _ q349 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q351 := Oom.fuse_neg _ _ _ _ _ _ q350 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q338 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                                (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powRow_lo _ _ q2 rfl 5 rfl (@Eq.refl Bool true))))
                              have q352 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 2501)
                              have q353 := Oom.fuse_cancel _ _ _ _ _ _ q352 q12 (Int.negSucc 4) (Int.ofNat 1) rfl
                              have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                              have q355 := Oom.fuse_pos _ _ _ _ _ _ q354 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q116
                              have q356 := Oom.fuse_right _ _ _ _ _ _ q23 q12 (Int.negSucc 4) (Int.negSucc 4) rfl
                              have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q358 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q359 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (@Eq.refl ℕ 5) (@Eq.refl Bool true)
                              have q360 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 4) q12 Oom.dotZ))) q359
                              have q361 := Oom.fuse_pos _ _ _ _ _ _ q358 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q355 q360
                              let q362 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q330 (Oom.dot (Int.negSucc 0) q14 (Oom.dot (Int.negSucc 4) q12 Oom.dotZ)))
                              have q363 := Oom.FM.Forward.constImp (Oom.Miss false q362) _ q361
                              have q364 := Oom.FM.Forward.lift3 _ _ _ _ q346 q351 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q122 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true)
                                (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q296 (Oom.FM.Forward.toHolds _ _ q120))) q363
                              have q365 := Oom.fuse_pos _ _ _ _ _ _ q341 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q364)
                              have q366 := Oom.fuse_neg _ _ _ _ _ _ q337 rfl rfl rfl true true q365
                              have q370 := fun (q1 : Nat.lt (X E * q2) q10) => have q332 := (fun (q329 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q20 (Oom.dot (Int.negSucc 0) q330 Oom.dotZ)))) => And.left
                                (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q330 q20 _ _ rfl) q329) :); have q367 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q332 q366) :);
                                have q368 := (Oom.fuse_pos _ _ _ _ _ _ q324 rfl rfl rfl true _ q328 q367 :);
                                (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q20 (Oom.dot (Int.ofNat 1) q18 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q10 _ (@Int.natAbs_sub_le q6 q9)) q320 q368 :)
                              exact Nat.le_of_not_gt q370)⟩

/-- Amount meets charge ceiling. -/
def accept (z : Signed (E.X * E.Y ^ 5)) : Prop :=
  (z.val : ℝ) ≤ E.M.denom * E.T.reserve

lemma accept_wire : Gates E.accept (E.X * E.Y ^ 12) :=
  (Gates.truth _).le (by (set_option backward.isDefEq.respectTransparency false in
                          let q2 := Y E ^ 12
                          let q3 := X E * Y E ^ 5
                          let q4 := Nat.card (Signed q3)
                          let q5 := 1 + q4
                          let q6 := 64 * q5
                          let q7 := width (Signed q3)
                          let q8 := width Prop + q7
                          let q9 := q6 * q8
                          let q11 := Oom.L q9
                          let q12 := Oom.L q8
                          let q13 := Oom.L q6
                          have q16 := fun (q10 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q11 (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.ofNat 1) q13 Oom.dotZ))))) (q14 : Oom.Miss false (Oom.dot
                            (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q11 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q9)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q11 _ _ _
                            (@Oom.Order.step _ _ q13 q12 _ _ rfl) rfl) q10) q14
                          have q17 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                          let q18 := Oom.L (Y E)
                          have q19 := Oom.fuse_right _ _ _ _ _ _ q17 q18 (Int.ofNat 6) (Int.negSucc 5) rfl
                          let q20 := Oom.L (X E)
                          have q21 := Oom.fuse_right _ _ _ _ _ _ q19 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q22 := Oom.fuse_left _ _ _ _ _ _ q21 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q23 := Oom.fuse_left _ _ _ _ _ _ q22 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.ofNat 16) (Int.negSucc 15) rfl
                          have q26 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                          have q27 := Oom.fuse_both _ _ _ _ _ _ q26 q18 (Int.negSucc 5) (Int.ofNat 1) (Int.negSucc 4) rfl
                          have q28 := Oom.fuse_left _ _ _ _ _ _ q27 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q29 := Oom.fuse_left _ _ _ _ _ _ q28 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.negSucc 15) (Int.ofNat 7) (Int.negSucc 8) rfl
                          have q32 := Oom.fuse_cancel _ _ _ _ _ _ q26 q18 (Int.negSucc 4) (Int.ofNat 5) rfl
                          have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.negSucc 8) (Int.ofNat 9) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                          let q37 := Oom.L q5
                          have q40 := fun (q36 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.ofNat 1) q37 (Oom.dot (Int.ofNat 1) (Oom.L 64) Oom.dotZ))))) (q38 : Oom.Miss false (Oom.dot
                            (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q13 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q6)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q13 _ _ _
                            (@Oom.Order.step _ _ _ q37 _ _ rfl) rfl) q36) q38
                          have q41 := Oom.fuse_right _ _ _ _ _ _ q17 q18 (Int.ofNat 5) (Int.negSucc 4) rfl
                          have q42 := Oom.fuse_right _ _ _ _ _ _ q41 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q43 := Oom.fuse_left _ _ _ _ _ _ q42 (Oom.L 64) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q44 := Oom.fuse_left _ _ _ _ _ _ q43 q37 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                          have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.ofNat 9) (Int.negSucc 8) rfl
                          have q47 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
                          have q48 := Oom.fuse_left _ _ _ _ _ _ q26 q18 (Int.negSucc 4) (Int.negSucc 4) rfl
                          have q49 := Oom.fuse_left _ _ _ _ _ _ q48 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                          have q52 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                          have q53 := Oom.fuse_both _ _ _ _ _ _ q52 q18 (Int.negSucc 4) (Int.negSucc 0) (Int.negSucc 2) rfl
                          have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                          have q56 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1501)
                          have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 q18 (Int.negSucc 2) (Int.ofNat 1) rfl
                          have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                          have q61 := fun (q59 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q18 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 500)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (power E)
                            (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q18 _ _ rfl) q59)
                          have q62 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 500 :))
                          have q63 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 499) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 500)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 500)))
                          have q64 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.V (shield 500)) (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
                          have q66 := Oom.fuse_pos _ _ _ _ _ _ q65 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q63
                          have q67 := Oom.fuse_left _ _ _ _ _ _ q17 (Oom.V (shield 500)) (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q68 := Oom.fuse_cancel _ _ _ _ _ _ q67 (Oom.L (2 ^ shield 500) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
                          have q70 := Oom.fuse_neg _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q66
                          have q71 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 500)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 500)) Oom.dotZ))) :) _ q62 q70
                          have q72 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
                          have q74 := Oom.fuse_pos _ _ _ _ _ _ q73 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q71)
                          have q75 := Oom.fuse_left _ _ _ _ _ _ q17 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q76 := Oom.fuse_cancel _ _ _ _ _ _ q75 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
                          have q78 := Oom.fuse_neg _ _ _ _ _ _ q77 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q74
                          have q79 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q61 q78)
                          have q80 := Oom.fuse_pos _ _ _ _ _ _ q58 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q79
                          have q83 := fun (q81 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q20 (Oom.dot (Int.negSucc 0) q18 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (higher E) (@Oom.Order.restore _ _ _ _
                            (@Oom.Order.step _ _ q18 q20 _ _ rfl) q81)
                          have q84 := Oom.fuse_pos _ _ _ _ _ _ q55 rfl rfl rfl true _ q80 (Oom.FM.Forward.toHolds _ _ q83)
                          have q85 := Oom.fuse_pos _ _ _ _ _ _ q51 rfl rfl rfl true _ q84 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                          have q86 := Oom.fuse_left _ _ _ _ _ _ q42 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q87 := Oom.fuse_cancel _ _ _ _ _ _ q86 q37 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q88 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                          have q89 := Oom.fuse_neg _ _ _ _ _ _ q88 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q85
                          let q90 := 2 * q3
                          let q91 := q90 + 1
                          have q92 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q91))
                          let q94 := Oom.L q90
                          let q95 := Oom.L q3
                          have q98 := fun (q93 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q94 (Oom.dot (Int.ofNat 1) q95 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ))))) (q96 : Oom.Miss false (Oom.dot
                            (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q94 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q90)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q94 _ _ _
                            (@Oom.Order.step _ _ _ q95 _ _ rfl) rfl) q93) q96
                          have q99 := Oom.fuse_left _ _ _ _ _ _ q42 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q100 := Oom.fuse_left _ _ _ _ _ _ q99 q95 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                          have q101 := Oom.fuse_cancel _ _ _ _ _ _ q100 q94 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                          let q104 := Oom.L (Y E ^ 5)
                          have q107 := fun (q103 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q95 (Oom.dot (Int.ofNat 1) q104 (Oom.dot (Int.ofNat 1) q20 Oom.dotZ))))) (q105 : Oom.Miss false (Oom.dot
                            (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q95 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q3)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q95 _ _ _
                            (@Oom.Order.step _ _ q20 q104 _ _ rfl) rfl) q103) q105
                          have q108 := Oom.fuse_cancel _ _ _ _ _ _ q41 q20 (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q109 := Oom.fuse_left _ _ _ _ _ _ q108 q104 (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q110 := Oom.fuse_cancel _ _ _ _ _ _ q109 q95 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q112 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (Y E ^ 5 :)) _ (@Eq.refl ℕ 5) (@Eq.refl Bool true)
                          have q113 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 2501)
                          have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q18 (Int.negSucc 4) (Int.ofNat 1) rfl
                          have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                          have q116 := Oom.fuse_pos _ _ _ _ _ _ q115 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q79
                          have q117 := Oom.fuse_cancel _ _ _ _ _ _ q41 q104 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                          have q119 := Oom.fuse_neg _ _ _ _ _ _ q118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q116
                          have q120 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q104 (Oom.dot (Int.ofNat 5) q18 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                            (Int.negSucc 0) q104 Oom.dotZ))) _ q112 (@Oom.FM.Forward.trivialImp _) q119
                          have q121 := Oom.fuse_cancel _ _ _ _ _ _ q32 q104 (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                          have q123 := Oom.fuse_pos _ _ _ _ _ _ q122 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q120)
                          have q124 := Oom.fuse_neg _ _ _ _ _ _ q111 rfl rfl rfl false false q123
                          have q125 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 6) (Int.ofNat 3001)
                          have q126 := Oom.fuse_cancel _ _ _ _ _ _ q125 q18 (Int.negSucc 5) (Int.ofNat 1) rfl
                          have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                          have q128 := Oom.fuse_pos _ _ _ _ _ _ q127 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q79
                          have q129 := Oom.fuse_both _ _ _ _ _ _ q26 q18 (Int.negSucc 4) (Int.negSucc 0) (Int.negSucc 5) rfl
                          have q130 := Oom.fuse_cancel _ _ _ _ _ _ q129 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                          have q132 := Oom.fuse_pos _ _ _ _ _ _ q131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q128 (Oom.FM.Forward.toHolds _ _ q83)
                          have q133 := Oom.fuse_cancel _ _ _ _ _ _ q42 q95 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                          have q135 := Oom.fuse_neg _ _ _ _ _ _ q134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q132
                          have q136 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q107 q124 q135)
                          have q137 := Oom.fuse_left _ _ _ _ _ _ q33 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 q95 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                          have q140 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                          have q142 := Oom.fuse_pos _ _ _ _ _ _ q141 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
                          have q143 := Oom.fuse_pos _ _ _ _ _ _ q139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q142 q136
                          have q144 := Oom.fuse_neg _ _ _ _ _ _ q102 rfl rfl rfl false false q143
                          have q145 := Oom.FM.Forward.lift2 _ _ _ q98 q144 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q42 q94 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1)))
                            (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q84)
                          have q146 := Oom.fuse_cancel _ _ _ _ _ _ q33 q94 (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q148 := Oom.fuse_pos _ _ _ _ _ _ q147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q145)
                          let q149 := Oom.L q91
                          have q150 := Oom.fuse_left _ _ _ _ _ _ q42 q94 (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q151 := Oom.fuse_cancel _ _ _ _ _ _ q150 q149 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                          have q153 := Oom.fuse_neg _ _ _ _ _ _ q152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q148
                          have q154 := Oom.fuse_cancel _ _ _ _ _ _ q86 q149 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                          have q156 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                          have q157 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                          have q158 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q157
                          have q159 := Oom.fuse_pos _ _ _ _ _ _ q156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q132 q158
                          have q160 := Oom.fuse_neg _ _ _ _ _ _ q155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q159
                          have q161 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q149 (Oom.dot (Int.ofNat 1) q94 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                            (Int.negSucc 0) q149 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q92 q153 q160
                          have q162 := Oom.fuse_cancel _ _ _ _ _ _ q33 q149 (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q164 := Oom.fuse_pos _ _ _ _ _ _ q163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q161)
                          let q165 := Oom.L q4
                          have q166 := Oom.fuse_left _ _ _ _ _ _ q42 q149 (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q167 := Oom.fuse_cancel _ _ _ _ _ _ q166 q165 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                          have q169 := Oom.fuse_neg _ _ _ _ _ _ q168 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q164
                          have q170 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q165 (Oom.dot (Int.ofNat 1) q149 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q4 _ (@Oom.eq_le q4 _
                            (@Signed.card q3))) q169
                          have q171 := Oom.fuse_cancel _ _ _ _ _ _ q33 q165 (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q173 := Oom.fuse_pos _ _ _ _ _ _ q172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q170)
                          have q174 := Oom.fuse_left _ _ _ _ _ _ q42 q165 (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q175 := Oom.fuse_cancel _ _ _ _ _ _ q174 q37 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q176 := Oom.fuse_both _ _ _ _ _ _ q175 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                          have q177 := Oom.fuse_neg _ _ _ _ _ _ q176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q173
                          have q178 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q37 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                            (Int.negSucc 0) q37 (Oom.dot (Int.ofNat 1) q165 Oom.dotZ)))) _ q47 q89 q177
                          have q179 := Oom.fuse_left _ _ _ _ _ _ q33 (Oom.L 64) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q180 := Oom.fuse_cancel _ _ _ _ _ _ q179 q37 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.negSucc 8) (Int.ofNat 3) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                          have q182 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L 64) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                          have q184 := Oom.fuse_pos _ _ _ _ _ _ q183 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 64 rfl 6 (@Eq.refl Bool true)))
                          have q185 := Oom.fuse_pos _ _ _ _ _ _ q181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q184 (Oom.FM.Forward.toHolds _ _ q178)
                          have q186 := Oom.fuse_neg _ _ _ _ _ _ q46 rfl rfl rfl false false q185
                          have q187 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1505)
                          have q188 := Oom.fuse_cancel _ _ _ _ _ _ q187 q18 (Int.negSucc 2) (Int.ofNat 1) rfl
                          have q189 := Oom.fuse_both _ _ _ _ _ _ q188 Oom.dotU (Int.negSucc 4) (Int.negSucc 499) (Int.negSucc 0) rfl
                          have q190 := Oom.fuse_pos _ _ _ _ _ _ q189 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q79
                          have q191 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 4) rfl
                          have q192 := Oom.fuse_pos _ _ _ _ _ _ q191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q190 (Oom.FM.Forward.toHolds _ _ q83)
                          have q193 := Oom.fuse_cancel _ _ _ _ _ _ q42 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.negSucc 0) (Int.ofNat 9) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                          have q195 := Oom.fuse_neg _ _ _ _ _ _ q194 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q192
                          have q196 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q40 q186 q195)
                          have q197 := Oom.fuse_pos _ _ _ _ _ _ q35 rfl rfl rfl true _ Oom.miss_zero q196
                          have q198 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
                          have q199 := Oom.fuse_right _ _ _ _ _ _ q17 q18 (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q200 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.L (width Prop)) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                          have q203 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 506)
                          have q204 := Oom.fuse_cancel _ _ _ _ _ _ q203 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.negSucc 5) (Int.negSucc 499) (Int.negSucc 0) rfl
                          have q206 := Oom.fuse_pos _ _ _ _ _ _ q205 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q79
                          have q207 := Oom.fuse_left _ _ _ _ _ _ q17 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q208 := Oom.fuse_cancel _ _ _ _ _ _ q207 (Oom.L (width Prop)) (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q209 := Oom.fuse_both _ _ _ _ _ _ q208 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                          have q210 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q211 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                          have q212 := Oom.fuse_pos _ _ _ _ _ _ q211 rfl rfl rfl true _ Oom.miss_zero q158
                          have q213 := Oom.fuse_neg _ _ _ _ _ _ q209 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q212
                          have q214 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Prop)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                            (Oom.eq_le _ _ width_prop)) q213
                          have q215 := Oom.fuse_left _ _ _ _ _ _ q26 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q216 := Oom.fuse_cancel _ _ _ _ _ _ q215 (Oom.L (width Prop)) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) rfl
                          have q218 := Oom.fuse_pos _ _ _ _ _ _ q217 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q206 (Oom.FM.Forward.toHolds _ _ q214)
                          have q219 := Oom.fuse_neg _ _ _ _ _ _ q202 rfl rfl rfl false false q218
                          let q220 := Nat.clog 2 q90
                          let q221 := max q220 (Nat.clog 2 1)
                          have q222 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q221 + 1)))
                          let q223 := Nat.clog 2 q3
                          have q224 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 2 + q223))
                          have q225 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 504)
                          have q226 := Oom.fuse_cancel _ _ _ _ _ _ q225 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.negSucc 3) (Int.negSucc 499) (Int.negSucc 0) rfl
                          have q228 := Oom.fuse_pos _ _ _ _ _ _ q227 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q79
                          have q229 := Oom.C.num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true) (@Eq.refl Bool true)
                          have q230 := Oom.fuse_cancel _ _ _ _ _ _ q207 (Oom.L (Nat.clog 2 2)) (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                          have q232 := Oom.fuse_neg _ _ _ _ _ _ q231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q212
                          have q233 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                            (Oom.eq_le _ _ q229)) q232
                          have q234 := Oom.fuse_cancel _ _ _ _ _ _ q215 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) rfl
                          have q236 := Oom.fuse_pos _ _ _ _ _ _ q235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q228 (Oom.FM.Forward.toHolds _ _ q233)
                          have q237 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.ofNat 1) rfl
                          let q238 := Oom.L (Nat.clog 2 2 + q223)
                          have q239 := Oom.fuse_cancel _ _ _ _ _ _ q237 q238 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                          have q241 := Oom.fuse_neg _ _ _ _ _ _ q240 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q236
                          let q242 := Nat.clog 2 (Y E ^ 5)
                          have q243 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 (X E) + q242))
                          have q244 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
                          have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q246 := Oom.fuse_cancel _ _ _ _ _ _ q245 (Oom.L (Nat.clog 2 (X E))) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q247 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 0) rfl
                          have q248 := Oom.fuse_pos _ _ _ _ _ _ q247 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_leRow _ _ (@logX E)))
                          have q249 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.L (Nat.clog 2 (X E))) (Int.ofNat 1) (Int.ofNat 1) rfl
                          let q250 := Oom.L (Nat.clog 2 (X E) + q242)
                          have q251 := Oom.fuse_cancel _ _ _ _ _ _ q249 q250 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                          have q253 := Oom.fuse_neg _ _ _ _ _ _ q252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q248
                          let q255 := Oom.L (Nat.clog 2 (Y E) * 5)
                          have q257 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 (Y E) * 5))
                          have q259 := fun (q254 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q255 (Oom.dot (Int.ofNat 1) (Oom.L 5) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (Y E))) Oom.dotZ)))))
                            (q256 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q255 Oom.dotZ))) => And.left q257 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q255 _ _ _
                            (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q254) q256
                          have q260 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.L (Nat.clog 2 (Y E))) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q261 := Oom.fuse_left _ _ _ _ _ _ q260 (Oom.L 5) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q262 := Oom.fuse_cancel _ _ _ _ _ _ q261 q255 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                          have q264 := Oom.fuse_cancel _ _ _ _ _ _ q26 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 (Oom.L (Nat.clog 2 (Y E))) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                          have q267 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (Y E))) (Oom.dot (Int.ofNat 1) q18 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (Oom.C.self (Y E)))
                          have q268 := Oom.fuse_pos _ _ _ _ _ _ q266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q267
                          have q269 := Oom.fuse_left _ _ _ _ _ _ q215 (Oom.L (Nat.clog 2 (Y E))) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q270 := Oom.fuse_cancel _ _ _ _ _ _ q269 (Oom.L 5) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q272 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 5) 3 (@Eq.refl Bool true)
                          have q273 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 5) Oom.dotZ)) q272
                          have q274 := Oom.fuse_pos _ _ _ _ _ _ q271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q268 q273
                          have q275 := Oom.fuse_neg _ _ _ _ _ _ q263 rfl rfl rfl false false q274
                          have q276 := Oom.FM.Forward.lift2 _ _ _ q259 q275 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q199 q255 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 3)))
                            (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q228)
                          have q277 := Oom.fuse_cancel _ _ _ _ _ _ q264 q255 (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q278 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                          have q279 := Oom.fuse_pos _ _ _ _ _ _ q278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q276)
                          have q280 := Oom.fuse_left _ _ _ _ _ _ q199 q255 (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q281 := Oom.fuse_cancel _ _ _ _ _ _ q280 (Oom.L q242) (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                          have q283 := Oom.fuse_neg _ _ _ _ _ _ q282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q279
                          have q284 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q242) (Oom.dot (Int.ofNat 1) q255 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.C.pow (Y E) 5)) q283
                          have q285 := Oom.fuse_cancel _ _ _ _ _ _ q264 (Oom.L q242) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q286 := Oom.fuse_both _ _ _ _ _ _ q285 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q287 := Oom.fuse_pos _ _ _ _ _ _ q286 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q284)
                          have q288 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.L q242) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q289 := Oom.fuse_cancel _ _ _ _ _ _ q288 q250 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q290 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                          have q291 := Oom.fuse_neg _ _ _ _ _ _ q290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q287
                          have q292 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q250 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (X E))) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q250 (Oom.dot (Int.ofNat 1) (Oom.L q242) Oom.dotZ)))) _ (And.left q243) q253 q291
                          have q293 := Oom.fuse_cancel _ _ _ _ _ _ q264 q250 (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q294 := Oom.fuse_both _ _ _ _ _ _ q293 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                          have q295 := Oom.fuse_pos _ _ _ _ _ _ q294 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q292)
                          have q296 := Oom.fuse_left _ _ _ _ _ _ q199 q250 (Int.ofNat 1) (Int.ofNat 1) rfl
                          let q297 := Oom.L q223
                          have q298 := Oom.fuse_cancel _ _ _ _ _ _ q296 q297 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                          have q300 := Oom.fuse_neg _ _ _ _ _ _ q299 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q295
                          have q301 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q297 (Oom.dot (Int.ofNat 1) q250 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q223 _ (@Oom.C.mul _ _)) q300
                          have q302 := Oom.fuse_cancel _ _ _ _ _ _ q264 q297 (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q303 := Oom.fuse_both _ _ _ _ _ _ q302 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                          have q304 := Oom.fuse_pos _ _ _ _ _ _ q303 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q301)
                          have q305 := Oom.fuse_left _ _ _ _ _ _ q199 q297 (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 q238 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q307 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                          have q308 := Oom.fuse_neg _ _ _ _ _ _ q307 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q304
                          have q309 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q238 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 2)) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q238 (Oom.dot (Int.ofNat 1) q297 Oom.dotZ)))) _ (And.left q224) q241 q308
                          have q310 := Oom.fuse_cancel _ _ _ _ _ _ q264 q238 (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q311 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                          have q312 := Oom.fuse_pos _ _ _ _ _ _ q311 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q309)
                          have q313 := Oom.fuse_left _ _ _ _ _ _ q199 q238 (Int.ofNat 1) (Int.ofNat 1) rfl
                          let q314 := Oom.L q220
                          have q315 := Oom.fuse_cancel _ _ _ _ _ _ q313 q314 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q316 := Oom.fuse_both _ _ _ _ _ _ q315 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                          have q317 := Oom.fuse_neg _ _ _ _ _ _ q316 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q312
                          have q318 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q314 (Oom.dot (Int.ofNat 1) q238 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q220 _ (@Oom.C.mul _ q3)) q317
                          have q319 := Oom.fuse_cancel _ _ _ _ _ _ q264 q314 (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                          have q321 := Oom.fuse_pos _ _ _ _ _ _ q320 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q318)
                          have q322 := Oom.fuse_left _ _ _ _ _ _ q199 q314 (Int.ofNat 1) (Int.ofNat 1) rfl
                          let q323 := Oom.L q221
                          have q324 := Oom.fuse_cancel _ _ _ _ _ _ q322 q323 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q325 := Oom.fuse_both _ _ _ _ _ _ q324 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                          have q326 := Oom.fuse_neg _ _ _ _ _ _ q325 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q321
                          have q327 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
                          have q328 := Oom.fuse_left _ _ _ _ _ _ q17 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q329 := Oom.fuse_cancel _ _ _ _ _ _ q328 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q330 := Oom.fuse_both _ _ _ _ _ _ q329 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q331 := Oom.fuse_cancel _ _ _ _ _ _ q26 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                          have q333 := Oom.fuse_pos _ _ _ _ _ _ q332 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                          have q334 := Oom.fuse_neg _ _ _ _ _ _ q330 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q333
                          have q335 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                            (Oom.eq_le _ _ q327)) q334
                          have q336 := Oom.fuse_cancel _ _ _ _ _ _ q215 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q337 := Oom.fuse_both _ _ _ _ _ _ q336 Oom.dotU (Int.negSucc 4) (Int.negSucc 0) (Int.negSucc 5) rfl
                          have q338 := Oom.fuse_pos _ _ _ _ _ _ q337 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q206 (Oom.FM.Forward.toHolds _ _ q335)
                          have q339 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q340 := Oom.fuse_cancel _ _ _ _ _ _ q339 q323 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                          have q342 := Oom.fuse_neg _ _ _ _ _ _ q341 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q338
                          have q343 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q323 (Oom.dot (Int.ofNat 1) q314 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                            (Int.negSucc 0) q323 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q221)) q326 q342
                          have q344 := Oom.fuse_cancel _ _ _ _ _ _ q264 q323 (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q345 := Oom.fuse_both _ _ _ _ _ _ q344 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                          have q346 := Oom.fuse_pos _ _ _ _ _ _ q345 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q343)
                          have q347 := Oom.fuse_left _ _ _ _ _ _ q199 q323 (Int.ofNat 1) (Int.ofNat 1) rfl
                          let q348 := Oom.L (q221 + 1)
                          have q349 := Oom.fuse_cancel _ _ _ _ _ _ q347 q348 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q350 := Oom.fuse_both _ _ _ _ _ _ q349 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                          have q351 := Oom.fuse_neg _ _ _ _ _ _ q350 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q346
                          have q352 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 505)
                          have q353 := Oom.fuse_cancel _ _ _ _ _ _ q352 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.negSucc 4) (Int.negSucc 499) (Int.negSucc 0) rfl
                          have q355 := Oom.fuse_pos _ _ _ _ _ _ q354 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q79
                          have q356 := Oom.fuse_cancel _ _ _ _ _ _ q215 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q357 := Oom.fuse_both _ _ _ _ _ _ q356 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) rfl
                          have q358 := Oom.fuse_pos _ _ _ _ _ _ q357 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q355 q158
                          have q359 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q360 := Oom.fuse_cancel _ _ _ _ _ _ q359 q348 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q361 := Oom.fuse_both _ _ _ _ _ _ q360 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                          have q362 := Oom.fuse_neg _ _ _ _ _ _ q361 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q358
                          have q363 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q348 (Oom.dot (Int.ofNat 1) q323 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                            (Int.negSucc 0) q348 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q222 q351 q362
                          have q364 := Oom.fuse_cancel _ _ _ _ _ _ q264 q348 (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q365 := Oom.fuse_both _ _ _ _ _ _ q364 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                          have q366 := Oom.fuse_pos _ _ _ _ _ _ q365 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q363)
                          have q367 := Oom.fuse_left _ _ _ _ _ _ q199 q348 (Int.ofNat 1) (Int.ofNat 1) rfl
                          let q368 := Oom.L (Nat.clog 2 q91)
                          have q369 := Oom.fuse_cancel _ _ _ _ _ _ q367 q368 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q370 := Oom.fuse_both _ _ _ _ _ _ q369 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                          have q371 := Oom.fuse_neg _ _ _ _ _ _ q370 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q366
                          have q372 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q368 (Oom.dot (Int.ofNat 1) q348 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add q90 _)) q371
                          have q373 := Oom.fuse_cancel _ _ _ _ _ _ q264 q368 (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q374 := Oom.fuse_both _ _ _ _ _ _ q373 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                          have q375 := Oom.fuse_pos _ _ _ _ _ _ q374 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q372)
                          have q376 := Oom.fuse_left _ _ _ _ _ _ q199 q368 (Int.ofNat 1) (Int.ofNat 1) rfl
                          let q377 := Oom.L q7
                          have q378 := Oom.fuse_cancel _ _ _ _ _ _ q376 q377 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q379 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                          have q380 := Oom.fuse_neg _ _ _ _ _ _ q379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q375
                          have q381 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q377 (Oom.dot (Int.ofNat 1) q368 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q7 _ (@Oom.eq_le q7 _
                            (@Signed.width_eq q3))) q380
                          have q382 := Oom.fuse_cancel _ _ _ _ _ _ q264 q377 (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q383 := Oom.fuse_both _ _ _ _ _ _ q382 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                          have q384 := Oom.fuse_pos _ _ _ _ _ _ q383 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q381)
                          have q385 := Oom.fuse_left _ _ _ _ _ _ q199 q377 (Int.ofNat 1) (Int.ofNat 1) rfl
                          have q386 := Oom.fuse_cancel _ _ _ _ _ _ q385 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                          have q388 := Oom.fuse_neg _ _ _ _ _ _ q387 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q384
                          have q389 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.ofNat 1) (Oom.L (width Prop)) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.ofNat 1) q377 Oom.dotZ)))) _ q198 q219 q388
                          have q390 := Oom.fuse_pos _ _ _ _ _ _ q31 rfl rfl rfl true _ q197 (Oom.FM.Forward.toHolds _ _ q389)
                          have q391 := Oom.fuse_neg _ _ _ _ _ _ q25 rfl rfl rfl false false q390
                          have q392 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 7) (Int.ofNat 3517)
                          have q393 := Oom.fuse_cancel _ _ _ _ _ _ q392 q18 (Int.negSucc 6) (Int.ofNat 1) rfl
                          have q394 := Oom.fuse_both _ _ _ _ _ _ q393 Oom.dotU (Int.negSucc 16) (Int.negSucc 499) (Int.negSucc 0) rfl
                          have q395 := Oom.fuse_pos _ _ _ _ _ _ q394 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q79
                          have q396 := Oom.fuse_both _ _ _ _ _ _ q26 q18 (Int.negSucc 5) (Int.negSucc 0) (Int.negSucc 6) rfl
                          have q397 := Oom.fuse_cancel _ _ _ _ _ _ q396 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q398 := Oom.fuse_both _ _ _ _ _ _ q397 Oom.dotU (Int.negSucc 16) (Int.ofNat 0) (Int.negSucc 16) rfl
                          have q399 := Oom.fuse_pos _ _ _ _ _ _ q398 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q395 (Oom.FM.Forward.toHolds _ _ q83)
                          have q400 := Oom.fuse_cancel _ _ _ _ _ _ q21 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q401 := Oom.fuse_both _ _ _ _ _ _ q400 Oom.dotU (Int.negSucc 0) (Int.ofNat 16) (Int.negSucc 16) (@Eq.refl ℤ (Int.negSucc 16))
                          have q402 := Oom.fuse_neg _ _ _ _ _ _ q401 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q399
                          have q403 := Oom.fuse_both _ _ _ _ _ _ q52 q18 (Int.ofNat 6) (Int.negSucc 11) (Int.negSucc 2) rfl
                          have q404 := Oom.fuse_cancel _ _ _ _ _ _ q403 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q405 := Oom.fuse_cancel _ _ _ _ _ _ q404 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q406 := Oom.fuse_both _ _ _ _ _ _ q405 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 16))
                          have q407 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1492)
                          have q408 := Oom.fuse_cancel _ _ _ _ _ _ q407 q18 (Int.negSucc 2) (Int.ofNat 1) rfl
                          have q409 := Oom.fuse_both _ _ _ _ _ _ q408 Oom.dotU (Int.ofNat 8) (Int.negSucc 499) (Int.negSucc 0) rfl
                          have q410 := Oom.fuse_pos _ _ _ _ _ _ q409 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q79
                          let q412 := Oom.L (X E * q2)
                          have q415 := Oom.fuse_right _ _ _ _ _ _ q17 q18 (Int.negSucc 11) (Int.ofNat 12) rfl
                          have q416 := Oom.fuse_right _ _ _ _ _ _ q415 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q417 := Oom.fuse_left _ _ _ _ _ _ q416 q412 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q418 := Oom.fuse_cancel _ _ _ _ _ _ q417 q11 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                          have q419 := Oom.fuse_both _ _ _ _ _ _ q418 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                          have q420 := Oom.fuse_cancel _ _ _ _ _ _ q26 q18 (Int.ofNat 12) (Int.negSucc 11) rfl
                          have q421 := Oom.fuse_cancel _ _ _ _ _ _ q420 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
                          have q422 := Oom.fuse_cancel _ _ _ _ _ _ q421 q412 (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q423 := Oom.fuse_both _ _ _ _ _ _ q422 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q428 := fun (q424 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q412 (Oom.dot (Int.negSucc 0) (Oom.L q2) (Oom.dot (Int.negSucc 0) q20 Oom.dotZ))))) (q425 : Oom.Miss false (Oom.dot
                            (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q20 Oom.dotZ))) (q426 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                            (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q412 _ _ _ (@Oom.Order.step _ _ q20 _ _ _ rfl) rfl) q424) q425 q426
                          have q429 := Oom.fuse_cancel _ _ _ _ _ _ q415 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q430 := Oom.fuse_left _ _ _ _ _ _ q429 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q431 := Oom.fuse_cancel _ _ _ _ _ _ q430 q412 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                          have q432 := Oom.fuse_both _ _ _ _ _ _ q431 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                          have q433 := Oom.fuse_neg _ _ _ _ _ _ q432 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q420 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                            (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powRow_lo _ _ q2 rfl 12 rfl (@Eq.refl Bool true))))
                          have q434 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 501)
                          have q435 := Oom.fuse_cancel _ _ _ _ _ _ q434 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q436 := Oom.fuse_both _ _ _ _ _ _ q435 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                          have q437 := Oom.fuse_pos _ _ _ _ _ _ q436 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q79
                          have q438 := Oom.fuse_right _ _ _ _ _ _ q26 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                          have q439 := Oom.fuse_cancel _ _ _ _ _ _ q438 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q440 := Oom.fuse_both _ _ _ _ _ _ q439 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                          have q441 := Oom.fuse_pos _ _ _ _ _ _ q440 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q437 (Oom.FM.Forward.toHolds _ _ q83)
                          let q442 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q412 (Oom.dot (Int.negSucc 0) q20 (Oom.dot (Int.negSucc 11) q18 Oom.dotZ)))
                          have q443 := Oom.FM.Forward.constImp (Oom.Miss false q442) _ q441
                          have q444 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 12) (Int.ofNat 6001)
                          have q445 := Oom.fuse_cancel _ _ _ _ _ _ q444 q18 (Int.negSucc 11) (Int.ofNat 1) rfl
                          have q446 := Oom.fuse_both _ _ _ _ _ _ q445 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                          have q447 := Oom.fuse_pos _ _ _ _ _ _ q446 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q79
                          have q448 := Oom.fuse_right _ _ _ _ _ _ q26 q18 (Int.negSucc 11) (Int.negSucc 11) rfl
                          have q449 := Oom.fuse_cancel _ _ _ _ _ _ q448 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                          have q450 := Oom.fuse_both _ _ _ _ _ _ q449 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                          have q451 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (@Eq.refl ℕ 12) (@Eq.refl Bool true)
                          have q452 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 11) q18 Oom.dotZ))) q451
                          have q453 := Oom.fuse_pos _ _ _ _ _ _ q450 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q447 q452
                          have q454 := Oom.FM.Forward.constImp (Oom.Miss false q442) _ q453
                          have q455 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q428 q433 q443 q454)
                          have q456 := Oom.fuse_pos _ _ _ _ _ _ q423 rfl rfl rfl true _ Oom.miss_zero q455
                          have q457 := Oom.fuse_neg _ _ _ _ _ _ q419 rfl rfl rfl true true q456
                          have q460 := fun (q1 : Nat.lt (X E * q2) q9) => have q414 := (fun (q411 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) q412 Oom.dotZ)))) => And.left
                            (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q412 q11 _ _ rfl) q411) :); have q458 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q414 q457) :);
                            have q459 := (Oom.fuse_pos _ _ _ _ _ _ q406 rfl rfl rfl false _ q410 q458 :); (Oom.FM.Forward.lift2 _ _ _ q16 q391 q402 q459 :)
                          exact Nat.le_of_not_gt q460))

lemma amount_wire : Gates E.amount (E.X * E.Y ^ 12) := by
  unfold amount
  refine (Signed.build (x := E.cash) (k := E.X * E.Y ^ 10) ?_ (fun k => (E.amount k).bound)).le ?_
  · unfold cash
    (suffices q0 : ∑ i : E.M.A, (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + shield (OfNat.ofNat (nat_lit 268435456)) * ((OfNat.ofNat (nat_lit 1) + zspan
       fun (s : Code E) => Nat.cast (s.width i).val) + zspan fun (s : Code E) => Market.coin E.M i) ^ OfNat.ofNat (nat_lit 2)) + Finset.card (α := E.M.A) Finset.univ * (OfNat.ofNat (nat_lit 1024) * (OfNat.ofNat (nat_lit 1) + OfNat.ofNat
       (nat_lit 2) * span fun (s : Code E) => ∑ i : E.M.A, Int.natAbs (Nat.cast (s.width i).val * Market.coin E.M i))) + (OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat
       (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : Code E) => s.lo.val) (span fun (s : Code E) => s.hi.val)) + (span fun (s : Code E) => Market.denom E.M * E.N) * (shield
       (OfNat.ofNat (nat_lit 2048)) * ((OfNat.ofNat (nat_lit 1) + span fun (s : Code E) => Market.denom E.M * E.N) + span fun (s : Code E) => s.lo.val + s.hi.val)) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 1024) * ((OfNat.ofNat
       (nat_lit 1) + zspan fun (s : Code E) => ∑ a : E.M.A, Nat.cast (s.width a).val * Market.coin E.M a) + zspan fun (s : Code E) => Nat.cast (Market.denom E.M * E.N * (s.lo.val + s.hi.val))) ≤ X E * Y E ^ OfNat.ofNat (nat_lit 10) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Key.bus_finite _ (@Finite.of_fintype E.M.A E.M.finA) E.w E.b
        have q3 := @Cost.map _ _ _ _ _ _ _ _ (fun s => s) _ (@Cost.own (Code E) (Key.bus E.M.A E.w E.b)) (Key.bus_proj_width E.M.A E.w E.b)
        have q7 := fun (q2 : E.M.A) => have q4 := (Cost.map (Cost.eval q3 q2) (@Gates.fin_val (E.w + 1)) :); have q5 := (@Cost.const (Code E) ℤ instBusInt (Deck.own (Code E)) (Market.coin E.M q2) :);
          (@Cost.mulInt _ _ _ _ _ _ q1 (Cost.map q4 Gates.castInt) q5 :)
        have q8 := @Cost.map _ _ _ _ _ _ _ _ (fun s => s) _ (@Cost.own (Code E) (Key.bus E.M.A E.w E.b)) (Key.bus_proj_lo E.M.A E.w E.b)
        have q9 := @Cost.map _ _ _ _ _ _ _ _ (fun s => s) _ (@Cost.own (Code E) (Key.bus E.M.A E.w E.b)) (Key.bus_proj_hi E.M.A E.w E.b)
        have q10 := @Cost.addNat _ _ _ _ _ _ q1 (Cost.map q8 (@Gates.fin_val (E.b + 1))) (Cost.map q9 (@Gates.fin_val (E.b + 1)))
        have q11 := @Cost.const (Code E) ℕ instBusNat (Deck.own (Code E)) (Market.denom E.M * E.N)
        have q12 := Cost.map (@Cost.mulNat _ _ _ _ _ _ q1 q11 q10) Gates.castInt
        have q13 := @Cost.subInt _ _ _ _ _ _ q1 (@Cost.sumInt _ _ _ q1 Finset.univ _ _ q7) q12
        exact Cost.le q13 q0)); (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := Y E ^ 10
                                 let q3 := E.M
                                 let q4 := E.w + 1
                                 let q5 := ∑ i : q3.A, (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + shield (OfNat.ofNat
                                   (nat_lit 268435456)) * ((OfNat.ofNat (nat_lit 1) + zspan fun (s : Key q3.A E.w E.b) => Nat.cast (s.width i).val) + zspan fun (s : Key q3.A E.w E.b) => Market.coin q3 i) ^ OfNat.ofNat (nat_lit 2))
                                 let q6 := span fun (s : Key q3.A E.w E.b) => ∑ i : q3.A, Int.natAbs (Nat.cast (s.width i).val * Market.coin q3 i)
                                 let q7 := 2 * q6
                                 let q8 := 1 + q7
                                 let q9 := 1024 * q8
                                 let q10 := Finset.card (α := q3.A) Finset.univ * q9
                                 let q11 := q5 + q10
                                 let q12 := E.b + 1
                                 let q13 := max (span fun (s : Key q3.A E.w E.b) => s.lo.val) (span fun (s : Key q3.A E.w E.b) => s.hi.val)
                                 let q14 := 16 * q13
                                 let q15 := 0 + 0 + 0 + (0 + 0 + 0) + q14
                                 let q16 := 0 + q15
                                 let q17 := Market.denom q3
                                 let q18 := E.N
                                 let q19 := q17 * q18
                                 let q20 := span fun (s : Key q3.A E.w E.b) => q19
                                 let q21 := 1 + q20
                                 let q22 := q21 + span fun (s : Key q3.A E.w E.b) => s.lo.val + s.hi.val
                                 let q23 := shield 2048 * q22
                                 let q24 := q20 * q23
                                 let q25 := q16 + q24
                                 let q26 := q25 + 0
                                 let q27 := q11 + q26
                                 let q28 := zspan fun (s : Key q3.A E.w E.b) => ∑ a : q3.A, Nat.cast (s.width a).val * Market.coin q3 a
                                 let q29 := 1 + q28
                                 let q30 := zspan fun (s : Key q3.A E.w E.b) => Nat.cast (q19 * (s.lo.val + s.hi.val))
                                 let q31 := q29 + q30
                                 let q32 := 1024 * q31
                                 let q33 := q27 + q32
                                 have q34 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q33))
                                 let q35 := Oom.L q33
                                 have q36 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                 let q37 := Oom.L (Y E)
                                 have q38 := Oom.fuse_right _ _ _ _ _ _ q36 q37 (Int.ofNat 3) (Int.negSucc 2) rfl
                                 let q39 := Oom.L q27
                                 have q40 := Oom.fuse_left _ _ _ _ _ _ q38 q39 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q35 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 1) (Int.ofNat 39) (Int.negSucc 37) rfl
                                 have q43 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                 have q44 := Oom.fuse_cancel _ _ _ _ _ _ q43 q37 (Int.negSucc 2) (Int.ofNat 3) rfl
                                 have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q39 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.negSucc 37) (Int.ofNat 38) (Int.ofNat 0) rfl
                                 have q47 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q27))
                                 have q48 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q11))
                                 let q50 := Nat.card q3.A
                                 let q51 := peak fun (i : q3.A) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + shield (OfNat.ofNat
                                   (nat_lit 268435456)) * ((OfNat.ofNat (nat_lit 1) + zspan fun (s : Key q3.A E.w E.b) => Nat.cast (s.width i).val) + zspan fun (s : Key q3.A E.w E.b) => Market.coin q3 i) ^ OfNat.ofNat (nat_lit 2)
                                 let q52 := Oom.L (q50 * q51)
                                 let q53 := Oom.L q51
                                 let q54 := Oom.L q50
                                 let q55 := Oom.dot (Int.ofNat 1) q54 Oom.dotZ
                                 have q58 := fun (q49 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q52 (Oom.dot (Int.ofNat 1) q53 q55)))) (q56 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q52 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q50 q51 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q52 _ _ _ (@Oom.Order.step _ _ q54 q53 _ q55 rfl) rfl) q49) q56
                                 have q59 := Oom.fuse_left _ _ _ _ _ _ q38 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q60 := Oom.fuse_left _ _ _ _ _ _ q59 q53 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 q52 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.ofNat 36) (Int.negSucc 35) (@Eq.refl ℤ (Int.negSucc 35))
                                 have q63 := Oom.fuse_both _ _ _ _ _ _ q43 q37 (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) rfl
                                 have q64 := Oom.fuse_left _ _ _ _ _ _ q63 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 q53 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.negSucc 35) (Int.ofNat 36) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q67 := Oom.fuse_right _ _ _ _ _ _ q36 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 let q68 := Job.base E.toJob
                                 have q69 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L q68) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 q54 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q72 := Oom.fuse_cancel _ _ _ _ _ _ q43 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L q68) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q75 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q68) (Oom.dot (Int.ofNat 1) q37 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (cover E))
                                 have q76 := Oom.fuse_pos _ _ _ _ _ _ q74 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q75
                                 have q77 := Oom.fuse_neg _ _ _ _ _ _ q71 rfl rfl rfl false false q76
                                 let q78 := Oom.dot (Int.ofNat 1) (Oom.L q68) Oom.dotZ
                                 have q79 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q54 q78))) _ (Oom.Laws.L_leRow _ _ (baseA E)) q77
                                 have q80 := Oom.fuse_cancel _ _ _ _ _ _ q72 q54 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q82 := Oom.fuse_pos _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q79)
                                 have q105 := fun (q83 : q3.A) => have q87 := (fun (q84 : Key q3.A E.w E.b) => have q85 := (Oom.eq_le _ _ (Int.natAbs_natCast ((q84.width q83).val)) :); have q86 := (Nat.le_trans (Nat.le_of_lt (@Oom.fin_lt q4
                                   (q84.width q83))) (Nat.le_refl q4) :); (Nat.le_trans q85 q86 :) :); have q88 := (Oom.Push.add _ _ _ _ (peak_le q87) (Nat.le_refl 1) :); have q89 := (@Eq.refl ℕ (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak
                                   fun (s : Key q3.A E.w E.b) => Int.natAbs (Nat.cast (s.width q83).val)) + OfNat.ofNat (nat_lit 1))) :); have q90 := (Oom.eq_le (span fun (s : Key q3.A E.w E.b) => Int.natAbs (Nat.cast
                                   (s.width q83).val)) _ q89 :); have q91 := (@Eq.refl ℕ (span fun (s : Key q3.A E.w E.b) => Int.natAbs (Nat.cast (s.width q83).val)) :); have q92 := (Oom.eq_le (zspan fun (s : Key q3.A E.w E.b) => Nat.cast
                                   (s.width q83).val) _ q91 :); have q93 := (Nat.le_trans q92 (Nat.le_trans q90 (Oom.Push.cLog _ _ q88)) :); have q95 := (fun (q94 : Key q3.A E.w E.b) => Nat.le_trans (baseCoin E q83) (Nat.le_refl q68) :);
                                   have q96 := (Oom.Push.add _ _ _ _ (peak_le q95) (Nat.le_refl 1) :); have q97 := (@Eq.refl ℕ (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : Key q3.A E.w E.b) => Int.natAbs
                                   (Market.coin q3 q83)) + OfNat.ofNat (nat_lit 1))) :); have q98 := (Oom.eq_le (span fun (s : Key q3.A E.w E.b) => Int.natAbs (Market.coin q3 q83)) _ q97 :); have q99 := (@Eq.refl ℕ (span fun
                                   (s : Key q3.A E.w E.b) => Int.natAbs (Market.coin q3 q83)) :); have q100 := (Oom.eq_le (zspan fun (s : Key q3.A E.w E.b) => Market.coin q3 q83) _ q99 :); have q101 := (Nat.le_trans q100 (Nat.le_trans q98
                                   (Oom.Push.cLog _ _ q96)) :); have q102 := (Oom.Push.add _ _ _ _ (Oom.Push.add _ _ _ _ (Nat.le_refl 1) q93) q101 :); have q103 := (Oom.Push.mul _ _ _ _ (Nat.le_refl (shield 268435456))
                                   (Oom.Push.pow _ 2 _ q102) :); (Oom.Push.add _ _ _ _ (Nat.le_refl (0 + 0 + 0 + 0 + 0)) q103 :)
                                 have q106 := Oom.fuse_right _ _ _ _ _ _ q36 q37 (Int.ofNat 2) (Int.negSucc 1) rfl
                                 let q107 := Nat.clog 2 (q4 + 1)
                                 let q108 := 1 + q107
                                 let q109 := Nat.clog 2 (q68 + 1)
                                 let q110 := q108 + q109
                                 let q111 := q110 ^ 2
                                 let q112 := shield 268435456 * q111
                                 let q113 := Oom.L (0 + 0 + 0 + 0 + 0 + q112)
                                 have q114 := Oom.fuse_left _ _ _ _ _ _ q106 q113 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 q53 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.ofNat 36) (Int.negSucc 35) (@Eq.refl ℤ (Int.negSucc 35))
                                 have q117 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0 + 0 + 0 + q112))
                                 let q119 := Oom.L q112
                                 let q120 := Oom.L q111
                                 have q123 := fun (q118 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q119 (Oom.dot (Int.ofNat 1) q120 (Oom.dot (Int.ofNat 1) (Oom.L (shield 268435456)) Oom.dotZ)))))
                                   (q121 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q119 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q112)) (@Oom.Order.restore _ _ _ _
                                   (@Oom.Order.ins _ q119 _ _ _ (@Oom.Order.step _ _ _ q120 _ _ rfl) rfl) q118) q121
                                 have q124 := Oom.fuse_left _ _ _ _ _ _ q106 (Oom.L (shield 268435456)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q125 := Oom.fuse_left _ _ _ _ _ _ q124 q120 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q126 := Oom.fuse_cancel _ _ _ _ _ _ q125 q119 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 0) (Int.ofNat 36) (Int.negSucc 35) (@Eq.refl ℤ (Int.negSucc 35))
                                 have q128 := Oom.fuse_cancel _ _ _ _ _ _ q43 q37 (Int.negSucc 1) (Int.ofNat 2) rfl
                                 have q129 := Oom.fuse_left _ _ _ _ _ _ q128 (Oom.L (shield 268435456)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q130 := Oom.fuse_cancel _ _ _ _ _ _ q129 q120 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.negSucc 35) (Int.ofNat 8) (Int.negSucc 27) (@Eq.refl ℤ (Int.negSucc 27))
                                 have q132 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L (shield 268435456)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q133 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.negSucc 27) (Int.ofNat 28) (Int.ofNat 0) rfl
                                 have q134 := Oom.Laws.L_num_up _ _ (shield_eq 268435456) 28 rfl
                                 have q135 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 28) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 268435456)) Oom.dotZ)) q134
                                 have q136 := Oom.fuse_pos _ _ _ _ _ _ q133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q135
                                 have q137 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q111) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                                 have q138 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                 have q139 := Oom.fuse_right _ _ _ _ _ _ q138 q37 (Int.ofNat 2) (Int.negSucc 0) rfl
                                 let q140 := Oom.L q110
                                 have q141 := Oom.fuse_left _ _ _ _ _ _ q139 q140 (Int.ofNat 2) (Int.ofNat 1) rfl
                                 have q142 := Oom.fuse_cancel _ _ _ _ _ _ q141 q120 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 3) rfl
                                 have q144 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q110))
                                 have q145 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q108))
                                 have q146 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 502)
                                 have q147 := Oom.fuse_cancel _ _ _ _ _ _ q146 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.negSucc 1) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q151 := fun (q149 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q37 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 500)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (power E)
                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q37 _ _ rfl) q149)
                                 have q152 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 500 :))
                                 have q153 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 499) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 500)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 500)))
                                 have q154 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.V (shield 500)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
                                 have q156 := Oom.fuse_pos _ _ _ _ _ _ q155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q153
                                 have q157 := Oom.fuse_left _ _ _ _ _ _ q36 (Oom.V (shield 500)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 (Oom.L (2 ^ shield 500) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
                                 have q160 := Oom.fuse_neg _ _ _ _ _ _ q159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q156
                                 have q161 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 500)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 500)) Oom.dotZ))) :) _ q152 q160
                                 have q162 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
                                 have q164 := Oom.fuse_pos _ _ _ _ _ _ q163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q161)
                                 have q165 := Oom.fuse_left _ _ _ _ _ _ q36 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
                                 have q168 := Oom.fuse_neg _ _ _ _ _ _ q167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q164
                                 have q169 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q151 q168)
                                 have q170 := Oom.fuse_pos _ _ _ _ _ _ q148 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q169
                                 have q171 := Oom.fuse_left _ _ _ _ _ _ q43 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q172 := Oom.fuse_cancel _ _ _ _ _ _ q171 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                                 have q174 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                 have q175 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q174
                                 have q176 := Oom.fuse_pos _ _ _ _ _ _ q173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q170 q175
                                 have q177 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q178 := Oom.L q108
                                 have q179 := Oom.fuse_cancel _ _ _ _ _ _ q177 q178 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q180 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q181 := Oom.fuse_neg _ _ _ _ _ _ q180 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q176
                                 let q182 := Nat.clog 2 q4
                                 let q183 := max q182 (Nat.clog 2 1)
                                 have q184 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q183 + 1)))
                                 let q185 := max (Nat.clog 2 E.w) (Nat.clog 2 1)
                                 have q186 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q185 + 1)))
                                 have q187 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L (Nat.clog 2 (X E))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q189 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (X E))) (Oom.dot (Int.ofNat 1) q37 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (logX E))
                                 have q190 := Oom.fuse_pos _ _ _ _ _ _ q188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q189
                                 have q191 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L (Nat.clog 2 (X E))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q192 := Oom.fuse_cancel _ _ _ _ _ _ q191 (Oom.L (Nat.clog 2 E.w)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q194 := Oom.fuse_neg _ _ _ _ _ _ q193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q190
                                 let q195 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (X E))) Oom.dotZ
                                 have q196 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 E.w)) q195))) _ (Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (hw E))) q194
                                 have q197 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L (Nat.clog 2 E.w)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q199 := Oom.fuse_pos _ _ _ _ _ _ q198 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q196)
                                 have q200 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L (Nat.clog 2 E.w)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q201 := Oom.L q185
                                 have q202 := Oom.fuse_cancel _ _ _ _ _ _ q200 q201 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q204 := Oom.fuse_neg _ _ _ _ _ _ q203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q199
                                 have q205 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 501)
                                 have q206 := Oom.fuse_cancel _ _ _ _ _ _ q205 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q207 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q208 := Oom.fuse_pos _ _ _ _ _ _ q207 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q169
                                 have q209 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 have q210 := Oom.fuse_left _ _ _ _ _ _ q36 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q213 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q214 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                 have q215 := Oom.fuse_pos _ _ _ _ _ _ q214 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                 have q216 := Oom.fuse_neg _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q215
                                 have q217 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                   (Oom.eq_le _ _ q209)) q216
                                 have q218 := Oom.fuse_cancel _ _ _ _ _ _ q171 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q220 := Oom.fuse_pos _ _ _ _ _ _ q219 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q208 (Oom.FM.Forward.toHolds _ _ q217)
                                 have q221 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q222 := Oom.fuse_cancel _ _ _ _ _ _ q221 q201 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q223 := Oom.fuse_both _ _ _ _ _ _ q222 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q224 := Oom.fuse_neg _ _ _ _ _ _ q223 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q220
                                 have q225 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q201 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 E.w)) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                   (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q201 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q185)) q204 q224
                                 have q226 := Oom.fuse_cancel _ _ _ _ _ _ q72 q201 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q228 := Oom.fuse_pos _ _ _ _ _ _ q227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q225)
                                 have q229 := Oom.fuse_left _ _ _ _ _ _ q67 q201 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q230 := Oom.L (q185 + 1)
                                 have q231 := Oom.fuse_cancel _ _ _ _ _ _ q229 q230 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q232 := Oom.fuse_both _ _ _ _ _ _ q231 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q233 := Oom.fuse_neg _ _ _ _ _ _ q232 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q228
                                 have q234 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 500)
                                 have q235 := Oom.fuse_cancel _ _ _ _ _ _ q234 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q236 := Oom.fuse_both _ _ _ _ _ _ q235 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q237 := Oom.fuse_pos _ _ _ _ _ _ q236 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q169
                                 have q238 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q239 := Oom.fuse_pos _ _ _ _ _ _ q238 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q237 q175
                                 have q240 := Oom.fuse_cancel _ _ _ _ _ _ q177 q230 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q241 := Oom.fuse_both _ _ _ _ _ _ q240 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q242 := Oom.fuse_neg _ _ _ _ _ _ q241 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q239
                                 have q243 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q230 (Oom.dot (Int.ofNat 1) q201 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q230 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q186 q233 q242
                                 have q244 := Oom.fuse_cancel _ _ _ _ _ _ q72 q230 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                 have q246 := Oom.fuse_pos _ _ _ _ _ _ q245 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q243)
                                 have q247 := Oom.fuse_left _ _ _ _ _ _ q67 q230 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q248 := Oom.fuse_cancel _ _ _ _ _ _ q247 (Oom.L q182) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q249 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q250 := Oom.fuse_neg _ _ _ _ _ _ q249 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q246
                                 have q251 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q182) (Oom.dot (Int.ofNat 1) q230 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q182 _
                                   (@Oom.C.add _ _)) q250
                                 have q252 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L q182) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q253 := Oom.fuse_both _ _ _ _ _ _ q252 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q254 := Oom.fuse_pos _ _ _ _ _ _ q253 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q251)
                                 let q255 := Oom.L q183
                                 have q256 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L q182) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q257 := Oom.fuse_cancel _ _ _ _ _ _ q256 q255 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q259 := Oom.fuse_neg _ _ _ _ _ _ q258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q254
                                 let q260 := Oom.dot (Int.ofNat 1) (Oom.L q182) Oom.dotZ
                                 have q261 := Oom.fuse_cancel _ _ _ _ _ _ q221 q255 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q263 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
                                 have q264 := Oom.fuse_pos _ _ _ _ _ _ q263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q170 (Oom.FM.Forward.toHolds _ _ q217)
                                 have q265 := Oom.fuse_neg _ _ _ _ _ _ q262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q264
                                 have q266 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q255 q260))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q255 (Oom.dot
                                   (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q183)) q259 q265
                                 have q267 := Oom.fuse_cancel _ _ _ _ _ _ q72 q255 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q268 := Oom.fuse_both _ _ _ _ _ _ q267 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                 have q269 := Oom.fuse_pos _ _ _ _ _ _ q268 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q266)
                                 have q270 := Oom.fuse_left _ _ _ _ _ _ q67 q255 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q271 := Oom.L (q183 + 1)
                                 have q272 := Oom.fuse_cancel _ _ _ _ _ _ q270 q271 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q273 := Oom.fuse_both _ _ _ _ _ _ q272 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q274 := Oom.fuse_neg _ _ _ _ _ _ q273 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q269
                                 have q275 := Oom.fuse_cancel _ _ _ _ _ _ q177 q271 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q277 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q278 := Oom.fuse_pos _ _ _ _ _ _ q277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q208 q175
                                 have q279 := Oom.fuse_neg _ _ _ _ _ _ q276 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q278
                                 have q280 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q271 (Oom.dot (Int.ofNat 1) q255 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q271 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q184 q274 q279
                                 have q281 := Oom.fuse_cancel _ _ _ _ _ _ q72 q271 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                 have q283 := Oom.fuse_pos _ _ _ _ _ _ q282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q280)
                                 have q284 := Oom.fuse_left _ _ _ _ _ _ q67 q271 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q285 := Oom.L q107
                                 have q286 := Oom.fuse_cancel _ _ _ _ _ _ q284 q285 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q288 := Oom.fuse_neg _ _ _ _ _ _ q287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q283
                                 have q289 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q285 (Oom.dot (Int.ofNat 1) q271 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q107 _ (@Oom.C.add q4 _)) q288
                                 have q290 := Oom.fuse_cancel _ _ _ _ _ _ q72 q285 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q291 := Oom.fuse_both _ _ _ _ _ _ q290 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                 have q292 := Oom.fuse_pos _ _ _ _ _ _ q291 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q289)
                                 have q293 := Oom.fuse_left _ _ _ _ _ _ q67 q285 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q294 := Oom.fuse_cancel _ _ _ _ _ _ q293 q178 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q295 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q296 := Oom.fuse_neg _ _ _ _ _ _ q295 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q292
                                 have q297 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q178 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q178 (Oom.dot (Int.ofNat 1) q285 Oom.dotZ)))) _ q145 q181 q296
                                 have q298 := Oom.fuse_cancel _ _ _ _ _ _ q72 q178 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                 have q300 := Oom.fuse_pos _ _ _ _ _ _ q299 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q297)
                                 have q301 := Oom.fuse_left _ _ _ _ _ _ q67 q178 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q302 := Oom.fuse_cancel _ _ _ _ _ _ q301 q140 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q303 := Oom.fuse_both _ _ _ _ _ _ q302 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q304 := Oom.fuse_neg _ _ _ _ _ _ q303 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q300
                                 have q305 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                 have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 let q307 := Oom.L q109
                                 have q308 := Oom.fuse_cancel _ _ _ _ _ _ q306 q307 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q309 := Oom.fuse_both _ _ _ _ _ _ q308 Oom.dotU (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1))
                                 let q310 := Nat.clog 2 q68
                                 let q311 := max q310 (Nat.clog 2 1)
                                 have q312 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q311 + 1)))
                                 have q313 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L q310) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q314 := Oom.fuse_both _ _ _ _ _ _ q313 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q315 := Oom.fuse_neg _ _ _ _ _ _ q314 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q76
                                 have q316 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q310) q78))) _ (Oom.Laws.L_leRow _ _ (Oom.C.self q68)) q315
                                 have q317 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L q310) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q319 := Oom.fuse_pos _ _ _ _ _ _ q318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q316)
                                 have q320 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L q310) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q321 := Oom.L q311
                                 have q322 := Oom.fuse_cancel _ _ _ _ _ _ q320 q321 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q323 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q324 := Oom.fuse_neg _ _ _ _ _ _ q323 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q319
                                 let q325 := Oom.dot (Int.ofNat 1) (Oom.L q310) Oom.dotZ
                                 have q326 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q321 q325))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q321 (Oom.dot
                                   (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q311)) q324 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q221 q321 _ _
                                   (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q220)
                                 have q327 := Oom.fuse_cancel _ _ _ _ _ _ q72 q321 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q329 := Oom.fuse_pos _ _ _ _ _ _ q328 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q326)
                                 have q330 := Oom.fuse_left _ _ _ _ _ _ q67 q321 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q331 := Oom.L (q311 + 1)
                                 have q332 := Oom.fuse_cancel _ _ _ _ _ _ q330 q331 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q333 := Oom.fuse_both _ _ _ _ _ _ q332 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q334 := Oom.fuse_neg _ _ _ _ _ _ q333 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q329
                                 have q335 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q331 (Oom.dot (Int.ofNat 1) q321 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q331 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q312 q334 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q177 q331 _ _ (@Eq.refl ℤ
                                   (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q239)
                                 have q336 := Oom.fuse_cancel _ _ _ _ _ _ q72 q331 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q337 := Oom.fuse_both _ _ _ _ _ _ q336 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                 have q338 := Oom.fuse_pos _ _ _ _ _ _ q337 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q335)
                                 have q339 := Oom.fuse_left _ _ _ _ _ _ q67 q331 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q340 := Oom.fuse_cancel _ _ _ _ _ _ q339 q307 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q342 := Oom.fuse_neg _ _ _ _ _ _ q341 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q338
                                 have q343 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q307 (Oom.dot (Int.ofNat 1) q331 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q109 _ (@Oom.C.add q68 _)) q342
                                 have q344 := Oom.fuse_pos _ _ _ _ _ _ q309 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q343)
                                 have q345 := Oom.fuse_left _ _ _ _ _ _ q67 q307 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q346 := Oom.fuse_cancel _ _ _ _ _ _ q345 q140 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q347 := Oom.fuse_both _ _ _ _ _ _ q346 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q348 := Oom.fuse_neg _ _ _ _ _ _ q347 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q344
                                 have q349 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q140 (Oom.dot (Int.ofNat 1) q178 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q140 (Oom.dot (Int.ofNat 1) q307 Oom.dotZ)))) _ q144 q304 q348
                                 have q350 := Oom.fuse_cancel _ _ _ _ _ _ q72 q140 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q351 := Oom.fuse_both _ _ _ _ _ _ q350 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                 have q352 := Oom.fuse_pos _ _ _ _ _ _ q351 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q349)
                                 have q353 := Oom.fuse_neg _ _ _ _ _ _ q143 rfl rfl rfl false false q352
                                 have q354 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1009)
                                 have q355 := Oom.fuse_cancel _ _ _ _ _ _ q354 q37 (Int.negSucc 1) (Int.ofNat 1) rfl
                                 have q356 := Oom.fuse_both _ _ _ _ _ _ q355 Oom.dotU (Int.negSucc 8) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q357 := Oom.fuse_pos _ _ _ _ _ _ q356 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q169
                                 have q358 := Oom.fuse_cancel _ _ _ _ _ _ q106 q120 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q359 := Oom.fuse_both _ _ _ _ _ _ q358 Oom.dotU (Int.negSucc 0) (Int.ofNat 8) (Int.negSucc 8) rfl
                                 have q360 := Oom.fuse_neg _ _ _ _ _ _ q359 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q357
                                 have q361 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q120 (Oom.dot (Int.ofNat 2) q140 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q120 Oom.dotZ))) _ q137 q353 q360
                                 have q362 := Oom.fuse_pos _ _ _ _ _ _ q131 rfl rfl rfl true _ q136 (Oom.FM.Forward.toHolds _ _ q361)
                                 have q363 := Oom.fuse_neg _ _ _ _ _ _ q127 rfl rfl rfl false false q362
                                 have q364 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1037)
                                 have q365 := Oom.fuse_cancel _ _ _ _ _ _ q364 q37 (Int.negSucc 1) (Int.ofNat 1) rfl
                                 have q366 := Oom.fuse_both _ _ _ _ _ _ q365 Oom.dotU (Int.negSucc 36) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q367 := Oom.fuse_pos _ _ _ _ _ _ q366 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q169
                                 have q368 := Oom.fuse_cancel _ _ _ _ _ _ q106 q119 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q369 := Oom.fuse_both _ _ _ _ _ _ q368 Oom.dotU (Int.negSucc 0) (Int.ofNat 36) (Int.negSucc 36) rfl
                                 have q370 := Oom.fuse_neg _ _ _ _ _ _ q369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q367
                                 have q371 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q123 q363 q370)
                                 have q372 := Oom.fuse_cancel _ _ _ _ _ _ q128 q119 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q373 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.negSucc 35) (Int.ofNat 36) (Int.ofNat 0) rfl
                                 have q374 := Oom.fuse_pos _ _ _ _ _ _ q373 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q371
                                 have q375 := Oom.fuse_left _ _ _ _ _ _ q106 q119 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q376 := Oom.fuse_cancel _ _ _ _ _ _ q375 q113 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q377 := Oom.fuse_both _ _ _ _ _ _ q376 Oom.dotU (Int.ofNat 0) (Int.ofNat 36) (Int.negSucc 35) (@Eq.refl ℤ (Int.negSucc 35))
                                 have q378 := Oom.fuse_neg _ _ _ _ _ _ q377 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q374
                                 have q379 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0 + 0 + 0))
                                 have q380 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0 + 0))
                                 have q381 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0)))
                                 have q382 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                 have q383 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q384 := Oom.fuse_pos _ _ _ _ _ _ q383 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                 have q385 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q384
                                 have q386 := Oom.fuse_cancel _ _ _ _ _ _ q210 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q388 := Oom.fuse_neg _ _ _ _ _ _ q387 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q215
                                 have q389 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q382) q388 q385
                                 have q390 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q391 := Oom.fuse_both _ _ _ _ _ _ q390 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q392 := Oom.fuse_pos _ _ _ _ _ _ q391 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q389)
                                 have q393 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) Oom.dotZ))) _ q392
                                 have q394 := Oom.fuse_cancel _ _ _ _ _ _ q210 (Oom.L (0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q395 := Oom.fuse_both _ _ _ _ _ _ q394 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q396 := Oom.fuse_neg _ _ _ _ _ _ q395 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q215
                                 have q397 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q381) q396 q393
                                 have q398 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q399 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q400 := Oom.fuse_pos _ _ _ _ _ _ q399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q397)
                                 have q401 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0 + 0)) Oom.dotZ))) _ q400
                                 have q402 := Oom.fuse_cancel _ _ _ _ _ _ q210 (Oom.L (0 + 0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q403 := Oom.fuse_both _ _ _ _ _ _ q402 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q404 := Oom.fuse_neg _ _ _ _ _ _ q403 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q215
                                 have q405 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right
                                   (And.right q380)) q404 q401
                                 have q406 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L (0 + 0 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q407 := Oom.fuse_both _ _ _ _ _ _ q406 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q408 := Oom.fuse_pos _ _ _ _ _ _ q407 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q405)
                                 have q409 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0 + 0 + 0)) Oom.dotZ))) _ q408
                                 have q410 := Oom.fuse_cancel _ _ _ _ _ _ q210 (Oom.L (0 + 0 + 0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q411 := Oom.fuse_both _ _ _ _ _ _ q410 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q412 := Oom.fuse_neg _ _ _ _ _ _ q411 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q215
                                 have q413 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0 + 0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right
                                   (And.right q379)) q412 q409
                                 have q414 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L (0 + 0 + 0 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q415 := Oom.fuse_both _ _ _ _ _ _ q414 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q416 := Oom.fuse_pos _ _ _ _ _ _ q415 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q413)
                                 have q417 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 36) Oom.dotU (Oom.dot (Int.negSucc 0) q113 (Oom.dot (Int.ofNat 2) q37 Oom.dotZ)))) _ q416
                                 have q418 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q113 (Oom.dot (Int.ofNat 1) q119 Oom.dotZ)))) _ _ (And.right (And.right q117)) q378 q417
                                 have q419 := Oom.fuse_cancel _ _ _ _ _ _ q128 q113 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.negSucc 35) (Int.ofNat 36) (Int.ofNat 0) rfl
                                 have q421 := Oom.fuse_pos _ _ _ _ _ _ q420 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q418)
                                 have q422 := Oom.fuse_neg _ _ _ _ _ _ q116 rfl rfl rfl false false q421
                                 have q423 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q53 (Oom.dot (Int.ofNat 1) q113 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q105)) q422
                                 have q424 := Oom.fuse_pos _ _ _ _ _ _ q66 rfl rfl rfl true _ q82 (Oom.FM.Forward.toHolds _ _ q423)
                                 have q425 := Oom.fuse_neg _ _ _ _ _ _ q62 rfl rfl rfl false false q424
                                 have q426 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1537)
                                 have q427 := Oom.fuse_cancel _ _ _ _ _ _ q426 q37 (Int.negSucc 2) (Int.ofNat 1) rfl
                                 have q428 := Oom.fuse_both _ _ _ _ _ _ q427 Oom.dotU (Int.negSucc 36) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q429 := Oom.fuse_pos _ _ _ _ _ _ q428 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q169
                                 have q430 := Oom.fuse_cancel _ _ _ _ _ _ q38 q52 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q431 := Oom.fuse_both _ _ _ _ _ _ q430 Oom.dotU (Int.negSucc 0) (Int.ofNat 36) (Int.negSucc 36) rfl
                                 have q432 := Oom.fuse_neg _ _ _ _ _ _ q431 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q429
                                 have q433 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q58 q425 q432)
                                 have q434 := Oom.fuse_cancel _ _ _ _ _ _ q44 q52 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q435 := Oom.fuse_both _ _ _ _ _ _ q434 Oom.dotU (Int.negSucc 35) (Int.ofNat 36) (Int.ofNat 0) rfl
                                 have q436 := Oom.fuse_pos _ _ _ _ _ _ q435 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q433
                                 have q437 := Oom.fuse_left _ _ _ _ _ _ q38 q52 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q438 := Oom.L q5
                                 have q439 := Oom.fuse_cancel _ _ _ _ _ _ q437 q438 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q440 := Oom.fuse_both _ _ _ _ _ _ q439 Oom.dotU (Int.ofNat 0) (Int.ofNat 36) (Int.negSucc 35) (@Eq.refl ℤ (Int.negSucc 35))
                                 have q441 := Oom.fuse_neg _ _ _ _ _ _ q440 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q436
                                 have q442 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q438 (Oom.dot (Int.ofNat 1) q52 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q5 _ (@Oom.sum_bound _ _ _)) q441
                                 have q443 := Oom.fuse_cancel _ _ _ _ _ _ q44 q438 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q444 := Oom.fuse_both _ _ _ _ _ _ q443 Oom.dotU (Int.negSucc 35) (Int.ofNat 36) (Int.ofNat 0) rfl
                                 have q445 := Oom.fuse_pos _ _ _ _ _ _ q444 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q442)
                                 have q446 := Oom.fuse_left _ _ _ _ _ _ q38 q438 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q447 := Oom.L q11
                                 have q448 := Oom.fuse_cancel _ _ _ _ _ _ q446 q447 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q449 := Oom.fuse_both _ _ _ _ _ _ q448 Oom.dotU (Int.ofNat 1) (Int.ofNat 37) (Int.negSucc 35) (@Eq.refl ℤ (Int.negSucc 35))
                                 have q450 := Oom.fuse_neg _ _ _ _ _ _ q449 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q445
                                 have q451 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 520)
                                 have q452 := Oom.fuse_cancel _ _ _ _ _ _ q451 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.negSucc 19) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q454 := Oom.fuse_pos _ _ _ _ _ _ q453 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q169
                                 let q456 := Oom.L q10
                                 let q457 := Oom.L q9
                                 have q460 := fun (q455 : Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q456 (Oom.dot (Int.ofNat (nat_lit 1)) q457 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L
                                   (Finset.card (α := q3.A) Finset.univ)) Oom.dotZ))))) (q458 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q456 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _
                                   (@Eq.refl ℕ q10)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q456 _ _ _ (@Oom.Order.step _ _ _ q457 _ _ rfl) rfl) q455) q458
                                 have q461 := Oom.fuse_left _ _ _ _ _ _ q106 (Oom.L (Finset.card (α := q3.A) Finset.univ)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q462 := Oom.fuse_left _ _ _ _ _ _ q461 q457 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q463 := Oom.fuse_cancel _ _ _ _ _ _ q462 q456 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q464 := Oom.fuse_both _ _ _ _ _ _ q463 Oom.dotU (Int.ofNat 0) (Int.ofNat 16) (Int.negSucc 15) (@Eq.refl ℤ (Int.negSucc 15))
                                 have q465 := Oom.fuse_both _ _ _ _ _ _ q43 q37 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q466 := Oom.fuse_left _ _ _ _ _ _ q465 (Oom.L (Finset.card (α := q3.A) Finset.univ)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q467 := Oom.fuse_cancel _ _ _ _ _ _ q466 q457 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q468 := Oom.fuse_both _ _ _ _ _ _ q467 Oom.dotU (Int.negSucc 15) (Int.ofNat 16) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q469 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Finset.card_univ q3.A q3.finA))
                                 have q470 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Oom.fcard q3.A q3.finA))
                                 have q471 := Oom.fuse_left _ _ _ _ _ _ q67 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q472 := Oom.fuse_cancel _ _ _ _ _ _ q471 (Oom.L (Fintype.card q3.A)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q473 := Oom.fuse_both _ _ _ _ _ _ q472 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q474 := Oom.fuse_neg _ _ _ _ _ _ q473 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q82
                                 have q475 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Fintype.card q3.A)) q55))) _ q470 q474
                                 have q476 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L (Fintype.card q3.A)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q477 := Oom.fuse_both _ _ _ _ _ _ q476 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q478 := Oom.fuse_pos _ _ _ _ _ _ q477 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q475)
                                 have q479 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L (Fintype.card q3.A)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q480 := Oom.fuse_cancel _ _ _ _ _ _ q479 (Oom.L (Finset.card (α := q3.A) Finset.univ)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q481 := Oom.fuse_both _ _ _ _ _ _ q480 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q482 := Oom.fuse_neg _ _ _ _ _ _ q481 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q478
                                 have q483 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (Finset.card (α := q3.A) Finset.univ)) (Oom.dot (Int.ofNat (nat_lit 1))
                                   (Oom.L (Fintype.card q3.A)) Oom.dotZ)))) _ q469 q482
                                 have q484 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L (Finset.card (α := q3.A) Finset.univ)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q485 := Oom.fuse_both _ _ _ _ _ _ q484 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q486 := Oom.fuse_pos _ _ _ _ _ _ q485 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q483)
                                 let q488 := Oom.L q8
                                 have q491 := fun (q487 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q457 (Oom.dot (Int.ofNat 1) q488 (Oom.dot (Int.ofNat 1) (Oom.L 1024) Oom.dotZ))))) (q489 : Oom.Miss false
                                   (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q457 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q9)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q457 _ _ _
                                   (@Oom.Order.step _ _ _ q488 _ _ rfl) rfl) q487) q489
                                 have q492 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q493 := Oom.fuse_left _ _ _ _ _ _ q492 q488 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q494 := Oom.fuse_cancel _ _ _ _ _ _ q493 q457 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q495 := Oom.fuse_both _ _ _ _ _ _ q494 Oom.dotU (Int.ofNat 0) (Int.ofNat 16) (Int.negSucc 15) (@Eq.refl ℤ (Int.negSucc 15))
                                 have q496 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
                                 have q497 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 505)
                                 have q498 := Oom.fuse_cancel _ _ _ _ _ _ q497 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q499 := Oom.fuse_both _ _ _ _ _ _ q498 Oom.dotU (Int.negSucc 4) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q500 := Oom.fuse_pos _ _ _ _ _ _ q499 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q169
                                 have q501 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) rfl
                                 have q502 := Oom.fuse_pos _ _ _ _ _ _ q501 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q500 q175
                                 have q503 := Oom.fuse_cancel _ _ _ _ _ _ q177 q488 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q504 := Oom.fuse_both _ _ _ _ _ _ q503 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                 have q505 := Oom.fuse_neg _ _ _ _ _ _ q504 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q502
                                 let q507 := Oom.L q7
                                 let q508 := Oom.L q6
                                 have q511 := fun (q506 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q507 (Oom.dot (Int.ofNat 1) q508 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ))))) (q509 : Oom.Miss false
                                   (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q507 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q7)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q507 _ _ _
                                   (@Oom.Order.step _ _ _ q508 _ _ rfl) rfl) q506) q509
                                 have q512 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q513 := Oom.fuse_left _ _ _ _ _ _ q512 q508 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q514 := Oom.fuse_cancel _ _ _ _ _ _ q513 q507 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q515 := Oom.fuse_both _ _ _ _ _ _ q514 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                 let q516 := peak fun (s : Key q3.A E.w E.b) => ∑ i : q3.A, Int.natAbs (Nat.cast (s.width i).val * Market.coin q3 i)
                                 let q517 := Nat.clog 2 q516
                                 let q518 := max q517 (Nat.clog 2 1)
                                 have q519 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q518 + 1)))
                                 have q528 := fun (q520 : Key q3.A E.w E.b) => have q526 := (fun (q521 : q3.A) => have q522 := (Oom.eq_le _ _ (Int.natAbs_natCast ((q520.width q521).val)) :); have q523 := (Nat.le_trans (Nat.le_of_lt
                                   (@Oom.fin_lt q4 (q520.width q521))) (Nat.le_refl q4) :); have q524 := (Oom.Push.mul _ _ _ _ (Nat.le_trans q522 q523) (Nat.le_trans (baseCoin E q521) (Nat.le_refl q68)) :); (Nat.le_trans (@Oom.eq_le _ _
                                   (@Int.natAbs_mul _ _)) q524 :) :); have q527 := (Oom.Push.mul _ _ _ _ (Nat.le_refl q50) (peak_le q526) :); (Nat.le_trans (@Oom.sum_bound _ _ _) q527 :)
                                 have q529 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q528))
                                 let q530 := q4 * q68
                                 let q531 := Nat.clog 2 q530
                                 have q532 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 q50 + q531))
                                 let q533 := Oom.L (Nat.clog 2 q50)
                                 have q534 := Oom.fuse_cancel _ _ _ _ _ _ q471 q533 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q535 := Oom.fuse_both _ _ _ _ _ _ q534 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q536 := Oom.fuse_neg _ _ _ _ _ _ q535 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q82
                                 have q537 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q533 q55))) _ (Oom.Laws.L_leRow _ _ (Oom.C.self q50)) q536
                                 have q538 := Oom.fuse_cancel _ _ _ _ _ _ q306 q533 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q539 := Oom.fuse_both _ _ _ _ _ _ q538 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q540 := Oom.fuse_pos _ _ _ _ _ _ q539 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q537)
                                 have q541 := Oom.fuse_left _ _ _ _ _ _ q67 q533 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q542 := Oom.L (Nat.clog 2 q50 + q531)
                                 have q543 := Oom.fuse_cancel _ _ _ _ _ _ q541 q542 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q544 := Oom.fuse_both _ _ _ _ _ _ q543 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q545 := Oom.fuse_neg _ _ _ _ _ _ q544 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q540
                                 let q546 := Oom.L (q182 + q310)
                                 have q547 := Oom.fuse_cancel _ _ _ _ _ _ q256 q546 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q548 := Oom.fuse_both _ _ _ _ _ _ q547 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q549 := Oom.fuse_neg _ _ _ _ _ _ q548 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q254
                                 have q550 := Oom.fuse_cancel _ _ _ _ _ _ q320 q546 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q551 := Oom.fuse_both _ _ _ _ _ _ q550 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q552 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q553 := Oom.fuse_pos _ _ _ _ _ _ q552 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q316)
                                 have q554 := Oom.fuse_neg _ _ _ _ _ _ q551 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q553
                                 have q555 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q546 q260))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q546 q325))) _
                                   (And.left (@Oom.Laws.L_add_up q182 q310 _ rfl)) q549 q554
                                 have q556 := Oom.fuse_cancel _ _ _ _ _ _ q72 q546 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q557 := Oom.fuse_both _ _ _ _ _ _ q556 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                 have q558 := Oom.fuse_pos _ _ _ _ _ _ q557 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q555)
                                 have q559 := Oom.fuse_left _ _ _ _ _ _ q67 q546 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q560 := Oom.L q531
                                 have q561 := Oom.fuse_cancel _ _ _ _ _ _ q559 q560 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q562 := Oom.fuse_both _ _ _ _ _ _ q561 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q563 := Oom.fuse_neg _ _ _ _ _ _ q562 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q558
                                 have q564 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q560 (Oom.dot (Int.ofNat 1) q546 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q531 _ (@Oom.C.mul q4 q68)) q563
                                 have q565 := Oom.fuse_cancel _ _ _ _ _ _ q72 q560 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q566 := Oom.fuse_both _ _ _ _ _ _ q565 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                 have q567 := Oom.fuse_pos _ _ _ _ _ _ q566 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q564)
                                 have q568 := Oom.fuse_left _ _ _ _ _ _ q67 q560 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q569 := Oom.fuse_cancel _ _ _ _ _ _ q568 q542 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q570 := Oom.fuse_both _ _ _ _ _ _ q569 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q571 := Oom.fuse_neg _ _ _ _ _ _ q570 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q567
                                 have q572 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q542 (Oom.dot (Int.ofNat 1) q533 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q542 (Oom.dot (Int.ofNat 1) q560 Oom.dotZ)))) _ (And.left q532) q545 q571
                                 have q573 := Oom.fuse_cancel _ _ _ _ _ _ q72 q542 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q574 := Oom.fuse_both _ _ _ _ _ _ q573 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                 have q575 := Oom.fuse_pos _ _ _ _ _ _ q574 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q572)
                                 have q576 := Oom.fuse_left _ _ _ _ _ _ q67 q542 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q577 := Oom.L (Nat.clog 2 (q50 * q530))
                                 have q578 := Oom.fuse_cancel _ _ _ _ _ _ q576 q577 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q579 := Oom.fuse_both _ _ _ _ _ _ q578 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q580 := Oom.fuse_neg _ _ _ _ _ _ q579 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q575
                                 have q581 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q577 (Oom.dot (Int.ofNat 1) q542 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul q50 _)) q580
                                 have q582 := Oom.fuse_cancel _ _ _ _ _ _ q72 q577 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q583 := Oom.fuse_both _ _ _ _ _ _ q582 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                 have q584 := Oom.fuse_pos _ _ _ _ _ _ q583 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q581)
                                 have q585 := Oom.fuse_left _ _ _ _ _ _ q67 q577 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q586 := Oom.L q517
                                 have q587 := Oom.fuse_cancel _ _ _ _ _ _ q585 q586 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q588 := Oom.fuse_both _ _ _ _ _ _ q587 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q589 := Oom.fuse_neg _ _ _ _ _ _ q588 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q584
                                 let q590 := Oom.dot (Int.ofNat 1) q577 Oom.dotZ
                                 have q591 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q586 q590))) _ q529 q589
                                 have q592 := Oom.fuse_cancel _ _ _ _ _ _ q72 q586 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q593 := Oom.fuse_both _ _ _ _ _ _ q592 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                 have q594 := Oom.fuse_pos _ _ _ _ _ _ q593 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q591)
                                 have q595 := Oom.fuse_left _ _ _ _ _ _ q67 q586 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q596 := Oom.L q518
                                 have q597 := Oom.fuse_cancel _ _ _ _ _ _ q595 q596 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q598 := Oom.fuse_both _ _ _ _ _ _ q597 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q599 := Oom.fuse_neg _ _ _ _ _ _ q598 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q594
                                 have q600 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 504)
                                 have q601 := Oom.fuse_cancel _ _ _ _ _ _ q600 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q602 := Oom.fuse_both _ _ _ _ _ _ q601 Oom.dotU (Int.negSucc 3) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q603 := Oom.fuse_pos _ _ _ _ _ _ q602 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q169
                                 have q604 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.negSucc 2) (Int.negSucc 0) (Int.negSucc 3) rfl
                                 have q605 := Oom.fuse_pos _ _ _ _ _ _ q604 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q603 (Oom.FM.Forward.toHolds _ _ q217)
                                 have q606 := Oom.fuse_cancel _ _ _ _ _ _ q221 q596 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q607 := Oom.fuse_both _ _ _ _ _ _ q606 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q608 := Oom.fuse_neg _ _ _ _ _ _ q607 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q605
                                 have q609 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q596 (Oom.dot (Int.ofNat 1) q586 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q596 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q518)) q599 q608
                                 have q610 := Oom.fuse_cancel _ _ _ _ _ _ q72 q596 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q611 := Oom.fuse_both _ _ _ _ _ _ q610 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                 have q612 := Oom.fuse_pos _ _ _ _ _ _ q611 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q609)
                                 have q613 := Oom.fuse_left _ _ _ _ _ _ q67 q596 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q614 := Oom.L (q518 + 1)
                                 have q615 := Oom.fuse_cancel _ _ _ _ _ _ q613 q614 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q616 := Oom.fuse_both _ _ _ _ _ _ q615 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q617 := Oom.fuse_neg _ _ _ _ _ _ q616 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q612
                                 have q618 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 503)
                                 have q619 := Oom.fuse_cancel _ _ _ _ _ _ q618 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q620 := Oom.fuse_both _ _ _ _ _ _ q619 Oom.dotU (Int.negSucc 2) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q621 := Oom.fuse_pos _ _ _ _ _ _ q620 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q169
                                 have q622 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
                                 have q623 := Oom.fuse_pos _ _ _ _ _ _ q622 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q621 q175
                                 have q624 := Oom.fuse_cancel _ _ _ _ _ _ q177 q614 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q625 := Oom.fuse_both _ _ _ _ _ _ q624 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q626 := Oom.fuse_neg _ _ _ _ _ _ q625 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q623
                                 have q627 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q614 (Oom.dot (Int.ofNat 1) q596 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q614 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q519 q617 q626
                                 have q628 := Oom.fuse_cancel _ _ _ _ _ _ q72 q614 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q629 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                 have q630 := Oom.fuse_pos _ _ _ _ _ _ q629 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q627)
                                 have q631 := Oom.fuse_left _ _ _ _ _ _ q67 q614 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q632 := Oom.L (Nat.clog 2 (q516 + 1))
                                 have q633 := Oom.fuse_cancel _ _ _ _ _ _ q631 q632 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q634 := Oom.fuse_both _ _ _ _ _ _ q633 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                 have q635 := Oom.fuse_neg _ _ _ _ _ _ q634 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q630
                                 have q636 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q632 (Oom.dot (Int.ofNat 1) q614 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q635
                                 have q637 := Oom.fuse_cancel _ _ _ _ _ _ q72 q632 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q638 := Oom.fuse_both _ _ _ _ _ _ q637 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                 have q639 := Oom.fuse_pos _ _ _ _ _ _ q638 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q636)
                                 have q640 := Oom.fuse_left _ _ _ _ _ _ q67 q632 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q641 := Oom.fuse_cancel _ _ _ _ _ _ q640 q508 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q642 := Oom.fuse_both _ _ _ _ _ _ q641 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                 have q643 := Oom.fuse_neg _ _ _ _ _ _ q642 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q639
                                 have q644 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q508 (Oom.dot (Int.ofNat 1) q632 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q6 _ (@Oom.eq_le q6 _ rfl)) q643
                                 have q645 := Oom.fuse_left _ _ _ _ _ _ q72 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q646 := Oom.fuse_cancel _ _ _ _ _ _ q645 q508 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q647 := Oom.fuse_both _ _ _ _ _ _ q646 Oom.dotU (Int.negSucc 4) (Int.ofNat 4) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q648 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q649 := Oom.fuse_both _ _ _ _ _ _ q648 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                 have q650 := Oom.fuse_pos _ _ _ _ _ _ q649 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)))
                                 have q651 := Oom.fuse_pos _ _ _ _ _ _ q647 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q650 (Oom.FM.Forward.toHolds _ _ q644)
                                 have q652 := Oom.fuse_neg _ _ _ _ _ _ q515 rfl rfl rfl false false q651
                                 have q653 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 506)
                                 have q654 := Oom.fuse_cancel _ _ _ _ _ _ q653 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q655 := Oom.fuse_both _ _ _ _ _ _ q654 Oom.dotU (Int.negSucc 5) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q656 := Oom.fuse_pos _ _ _ _ _ _ q655 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q169
                                 have q657 := Oom.fuse_cancel _ _ _ _ _ _ q67 q507 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q658 := Oom.fuse_both _ _ _ _ _ _ q657 Oom.dotU (Int.negSucc 0) (Int.ofNat 5) (Int.negSucc 5) rfl
                                 have q659 := Oom.fuse_neg _ _ _ _ _ _ q658 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q656
                                 have q660 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q511 q652 q659)
                                 have q661 := Oom.fuse_cancel _ _ _ _ _ _ q72 q507 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q662 := Oom.fuse_both _ _ _ _ _ _ q661 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                                 have q663 := Oom.fuse_pos _ _ _ _ _ _ q662 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q660
                                 have q664 := Oom.fuse_left _ _ _ _ _ _ q67 q507 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q665 := Oom.fuse_cancel _ _ _ _ _ _ q664 q488 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q666 := Oom.fuse_both _ _ _ _ _ _ q665 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                 have q667 := Oom.fuse_neg _ _ _ _ _ _ q666 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q663
                                 have q668 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q488 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q488 (Oom.dot (Int.ofNat 1) q507 Oom.dotZ)))) _ q496 q505 q667
                                 have q669 := Oom.fuse_left _ _ _ _ _ _ q72 (Oom.L 1024) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q670 := Oom.fuse_cancel _ _ _ _ _ _ q669 q488 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q671 := Oom.fuse_both _ _ _ _ _ _ q670 Oom.dotU (Int.negSucc 15) (Int.ofNat 6) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                                 have q672 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L 1024) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q673 := Oom.fuse_both _ _ _ _ _ _ q672 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) rfl
                                 have q674 := Oom.fuse_pos _ _ _ _ _ _ q673 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1024 rfl 10 (@Eq.refl Bool true)))
                                 have q675 := Oom.fuse_pos _ _ _ _ _ _ q671 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q674 (Oom.FM.Forward.toHolds _ _ q668)
                                 have q676 := Oom.fuse_neg _ _ _ _ _ _ q495 rfl rfl rfl false false q675
                                 have q677 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 517)
                                 have q678 := Oom.fuse_cancel _ _ _ _ _ _ q677 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q679 := Oom.fuse_both _ _ _ _ _ _ q678 Oom.dotU (Int.negSucc 16) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q680 := Oom.fuse_pos _ _ _ _ _ _ q679 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q169
                                 have q681 := Oom.fuse_cancel _ _ _ _ _ _ q67 q457 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q682 := Oom.fuse_both _ _ _ _ _ _ q681 Oom.dotU (Int.negSucc 0) (Int.ofNat 16) (Int.negSucc 16) rfl
                                 have q683 := Oom.fuse_neg _ _ _ _ _ _ q682 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q680
                                 have q684 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q491 q676 q683)
                                 have q685 := Oom.fuse_pos _ _ _ _ _ _ q468 rfl rfl rfl true _ q486 q684
                                 have q686 := Oom.fuse_neg _ _ _ _ _ _ q464 rfl rfl rfl false false q685
                                 have q687 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1017)
                                 have q688 := Oom.fuse_cancel _ _ _ _ _ _ q687 q37 (Int.negSucc 1) (Int.ofNat 1) rfl
                                 have q689 := Oom.fuse_both _ _ _ _ _ _ q688 Oom.dotU (Int.negSucc 16) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q690 := Oom.fuse_pos _ _ _ _ _ _ q689 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q169
                                 have q691 := Oom.fuse_cancel _ _ _ _ _ _ q106 q456 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q692 := Oom.fuse_both _ _ _ _ _ _ q691 Oom.dotU (Int.negSucc 0) (Int.ofNat 16) (Int.negSucc 16) rfl
                                 have q693 := Oom.fuse_neg _ _ _ _ _ _ q692 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q690
                                 have q694 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q460 q686 q693)
                                 have q695 := Oom.fuse_cancel _ _ _ _ _ _ q63 q456 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q696 := Oom.fuse_both _ _ _ _ _ _ q695 Oom.dotU (Int.negSucc 35) (Int.ofNat 16) (Int.negSucc 19) rfl
                                 have q697 := Oom.fuse_pos _ _ _ _ _ _ q696 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q454 q694
                                 have q698 := Oom.fuse_left _ _ _ _ _ _ q38 q456 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q699 := Oom.fuse_cancel _ _ _ _ _ _ q698 q447 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q700 := Oom.fuse_both _ _ _ _ _ _ q699 Oom.dotU (Int.ofNat 1) (Int.ofNat 37) (Int.negSucc 35) (@Eq.refl ℤ (Int.negSucc 35))
                                 have q701 := Oom.fuse_neg _ _ _ _ _ _ q700 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q697
                                 have q702 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q447 (Oom.dot (Int.ofNat 1) q438 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q447 (Oom.dot (Int.ofNat 1) q456 Oom.dotZ)))) _ q48 q450 q701
                                 have q703 := Oom.fuse_cancel _ _ _ _ _ _ q44 q447 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q704 := Oom.fuse_both _ _ _ _ _ _ q703 Oom.dotU (Int.negSucc 36) (Int.ofNat 37) (Int.ofNat 0) rfl
                                 have q705 := Oom.fuse_pos _ _ _ _ _ _ q704 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q702)
                                 have q706 := Oom.fuse_left _ _ _ _ _ _ q38 q447 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q707 := Oom.fuse_cancel _ _ _ _ _ _ q706 q39 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q708 := Oom.fuse_both _ _ _ _ _ _ q707 Oom.dotU (Int.ofNat 1) (Int.ofNat 38) (Int.negSucc 36) (@Eq.refl ℤ (Int.negSucc 36))
                                 have q709 := Oom.fuse_neg _ _ _ _ _ _ q708 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q705
                                 have q710 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 519)
                                 have q711 := Oom.fuse_cancel _ _ _ _ _ _ q710 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q712 := Oom.fuse_both _ _ _ _ _ _ q711 Oom.dotU (Int.negSucc 18) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q713 := Oom.fuse_pos _ _ _ _ _ _ q712 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q169
                                 have q714 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q26))
                                 have q715 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q25))
                                 have q716 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 511)
                                 have q717 := Oom.fuse_cancel _ _ _ _ _ _ q716 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q718 := Oom.fuse_both _ _ _ _ _ _ q717 Oom.dotU (Int.negSucc 10) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q719 := Oom.fuse_pos _ _ _ _ _ _ q718 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q169
                                 have q720 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q16))
                                 have q721 := And.right (And.right (@Oom.Laws.L_add_up _ q14 q15 rfl))
                                 let q723 := Oom.L q14
                                 let q724 := Oom.L q13
                                 have q727 := fun (q722 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q723 (Oom.dot (Int.ofNat 1) q724 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ))))) (q725 : Oom.Miss false
                                   (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q723 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q14)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q723 _ _ _
                                   (@Oom.Order.step _ _ _ q724 _ _ rfl) rfl) q722) q725
                                 have q728 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q729 := Oom.fuse_left _ _ _ _ _ _ q728 q724 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q730 := Oom.fuse_cancel _ _ _ _ _ _ q729 q723 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q731 := Oom.fuse_both _ _ _ _ _ _ q730 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                 let q732 := Nat.clog (OfNat.ofNat (nat_lit 2)) (peak fun (s : Key q3.A E.w E.b) => s.lo.val)
                                 let q733 := max q732 (Nat.clog 2 1)
                                 have q734 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q733 + 1)))
                                 have q737 := fun (q735 : Key q3.A E.w E.b) => Nat.le_trans (Nat.le_of_lt (@Oom.fin_lt q12 q735.lo)) (Nat.le_refl q12)
                                 have q738 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q737))
                                 let q739 := max (Nat.clog 2 E.b) (Nat.clog 2 1)
                                 have q740 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q739 + 1)))
                                 have q741 := Oom.fuse_cancel _ _ _ _ _ _ q191 (Oom.L (Nat.clog 2 E.b)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q742 := Oom.fuse_both _ _ _ _ _ _ q741 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q743 := Oom.fuse_neg _ _ _ _ _ _ q742 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q190
                                 have q744 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 E.b)) q195))) _ (Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (hb E))) q743
                                 have q745 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L (Nat.clog 2 E.b)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q746 := Oom.fuse_both _ _ _ _ _ _ q745 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q747 := Oom.fuse_pos _ _ _ _ _ _ q746 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q744)
                                 have q748 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L (Nat.clog 2 E.b)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q749 := Oom.L q739
                                 have q750 := Oom.fuse_cancel _ _ _ _ _ _ q748 q749 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q751 := Oom.fuse_both _ _ _ _ _ _ q750 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q752 := Oom.fuse_neg _ _ _ _ _ _ q751 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q747
                                 have q753 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q749 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 E.b)) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                   (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q749 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q739)) q752 (@Oom.fuse_neg _ _ _ _ _ _
                                   (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q221 q749 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) _ _ q220)
                                 have q754 := Oom.fuse_cancel _ _ _ _ _ _ q72 q749 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q755 := Oom.fuse_both _ _ _ _ _ _ q754 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q756 := Oom.fuse_pos _ _ _ _ _ _ q755 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q753)
                                 have q757 := Oom.fuse_left _ _ _ _ _ _ q67 q749 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q758 := Oom.L (q739 + 1)
                                 have q759 := Oom.fuse_cancel _ _ _ _ _ _ q757 q758 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q760 := Oom.fuse_both _ _ _ _ _ _ q759 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q761 := Oom.fuse_neg _ _ _ _ _ _ q760 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q756
                                 have q762 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q758 (Oom.dot (Int.ofNat 1) q749 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q758 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q740 q761 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q177 q758 _ _ (@Eq.refl ℤ
                                   (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q239)
                                 have q763 := Oom.fuse_cancel _ _ _ _ _ _ q72 q758 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q764 := Oom.fuse_both _ _ _ _ _ _ q763 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                 have q765 := Oom.fuse_pos _ _ _ _ _ _ q764 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q762)
                                 have q766 := Oom.fuse_left _ _ _ _ _ _ q67 q758 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q767 := Nat.clog 2 q12
                                 have q768 := Oom.fuse_cancel _ _ _ _ _ _ q766 (Oom.L q767) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q769 := Oom.fuse_both _ _ _ _ _ _ q768 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q770 := Oom.fuse_neg _ _ _ _ _ _ q769 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q765
                                 have q771 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q767) (Oom.dot (Int.ofNat 1) q758 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                   (@Oom.C.add _ _)) q770
                                 have q772 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L q767) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q773 := Oom.fuse_both _ _ _ _ _ _ q772 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q774 := Oom.fuse_pos _ _ _ _ _ _ q773 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q771)
                                 have q775 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L q767) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q776 := Oom.fuse_cancel _ _ _ _ _ _ q775 (Oom.L q732) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q777 := Oom.fuse_both _ _ _ _ _ _ q776 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q778 := Oom.fuse_neg _ _ _ _ _ _ q777 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q774
                                 let q779 := Oom.dot (Int.ofNat 1) (Oom.L q767) Oom.dotZ
                                 have q780 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q732) q779))) _ q738 q778
                                 have q781 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L q732) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q782 := Oom.fuse_both _ _ _ _ _ _ q781 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q783 := Oom.fuse_pos _ _ _ _ _ _ q782 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q780)
                                 let q784 := Oom.L q733
                                 have q785 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L q732) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q786 := Oom.fuse_cancel _ _ _ _ _ _ q785 q784 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q787 := Oom.fuse_both _ _ _ _ _ _ q786 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q788 := Oom.fuse_neg _ _ _ _ _ _ q787 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q783
                                 have q789 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q784 (Oom.dot (Int.ofNat 1) (Oom.L q732) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                   (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q784 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q733)) q788 (@Oom.fuse_neg _ _ _ _ _ _
                                   (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q221 q784 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) _ _ q264)
                                 have q790 := Oom.fuse_cancel _ _ _ _ _ _ q72 q784 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q791 := Oom.fuse_both _ _ _ _ _ _ q790 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                 have q792 := Oom.fuse_pos _ _ _ _ _ _ q791 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q789)
                                 have q793 := Oom.fuse_left _ _ _ _ _ _ q67 q784 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q794 := Oom.L (q733 + 1)
                                 have q795 := Oom.fuse_cancel _ _ _ _ _ _ q793 q794 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q796 := Oom.fuse_both _ _ _ _ _ _ q795 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q797 := Oom.fuse_neg _ _ _ _ _ _ q796 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q792
                                 have q798 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q794 (Oom.dot (Int.ofNat 1) q784 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q794 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q734 q797 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q177 q794 _ _ (@Eq.refl ℤ
                                   (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q278)
                                 have q799 := Oom.fuse_cancel _ _ _ _ _ _ q72 q794 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q800 := Oom.fuse_both _ _ _ _ _ _ q799 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                 have q801 := Oom.fuse_pos _ _ _ _ _ _ q800 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q798)
                                 have q802 := Oom.fuse_left _ _ _ _ _ _ q67 q794 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q803 := Oom.L (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : Key q3.A E.w E.b) => s.lo.val) + OfNat.ofNat (nat_lit 1)))
                                 have q804 := Oom.fuse_cancel _ _ _ _ _ _ q802 q803 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q805 := Oom.fuse_both _ _ _ _ _ _ q804 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q806 := Oom.fuse_neg _ _ _ _ _ _ q805 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q801
                                 have q807 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q803 (Oom.dot (Int.ofNat 1) q794 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q806
                                 have q808 := Oom.fuse_cancel _ _ _ _ _ _ q72 q803 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q809 := Oom.fuse_both _ _ _ _ _ _ q808 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                 have q810 := Oom.fuse_pos _ _ _ _ _ _ q809 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q807)
                                 have q811 := Oom.fuse_left _ _ _ _ _ _ q67 q803 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q812 := Oom.fuse_cancel _ _ _ _ _ _ q811 (Oom.L (span fun (s : Key q3.A E.w E.b) => s.lo.val)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q813 := Oom.fuse_both _ _ _ _ _ _ q812 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q814 := Oom.fuse_neg _ _ _ _ _ _ q813 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q810
                                 have q815 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (span fun (s : Key q3.A E.w E.b) => s.lo.val)) (Oom.dot (Int.ofNat
                                   (nat_lit 1)) q803 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q814
                                 have q816 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L (span fun (s : Key q3.A E.w E.b) => s.lo.val)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q817 := Oom.fuse_both _ _ _ _ _ _ q816 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                 have q818 := Oom.fuse_pos _ _ _ _ _ _ q817 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q815)
                                 have q819 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L (span fun (s : Key q3.A E.w E.b) => s.lo.val)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q820 := Oom.fuse_cancel _ _ _ _ _ _ q819 q724 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q821 := Oom.fuse_both _ _ _ _ _ _ q820 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q822 := Oom.fuse_neg _ _ _ _ _ _ q821 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q818
                                 let q823 := Nat.clog (OfNat.ofNat (nat_lit 2)) (peak fun (s : Key q3.A E.w E.b) => s.hi.val)
                                 let q824 := max q823 (Nat.clog 2 1)
                                 have q825 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q824 + 1)))
                                 have q828 := fun (q826 : Key q3.A E.w E.b) => Nat.le_trans (Nat.le_of_lt (@Oom.fin_lt q12 q826.hi)) (Nat.le_refl q12)
                                 have q829 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q828))
                                 have q830 := Oom.fuse_cancel _ _ _ _ _ _ q775 (Oom.L q823) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q831 := Oom.fuse_both _ _ _ _ _ _ q830 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q832 := Oom.fuse_neg _ _ _ _ _ _ q831 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q774
                                 have q833 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q823) q779))) _ q829 q832
                                 have q834 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L q823) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q835 := Oom.fuse_both _ _ _ _ _ _ q834 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q836 := Oom.fuse_pos _ _ _ _ _ _ q835 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q833)
                                 let q837 := Oom.L q824
                                 have q838 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L q823) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q839 := Oom.fuse_cancel _ _ _ _ _ _ q838 q837 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q840 := Oom.fuse_both _ _ _ _ _ _ q839 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q841 := Oom.fuse_neg _ _ _ _ _ _ q840 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q836
                                 have q842 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q837 (Oom.dot (Int.ofNat 1) (Oom.L q823) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                   (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q837 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q824)) q841 (@Oom.fuse_neg _ _ _ _ _ _
                                   (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q221 q837 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) _ _ q264)
                                 have q843 := Oom.fuse_cancel _ _ _ _ _ _ q72 q837 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q844 := Oom.fuse_both _ _ _ _ _ _ q843 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                 have q845 := Oom.fuse_pos _ _ _ _ _ _ q844 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q842)
                                 have q846 := Oom.fuse_left _ _ _ _ _ _ q67 q837 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q847 := Oom.L (q824 + 1)
                                 have q848 := Oom.fuse_cancel _ _ _ _ _ _ q846 q847 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q849 := Oom.fuse_both _ _ _ _ _ _ q848 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q850 := Oom.fuse_neg _ _ _ _ _ _ q849 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q845
                                 have q851 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q847 (Oom.dot (Int.ofNat 1) q837 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q847 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q825 q850 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q177 q847 _ _ (@Eq.refl ℤ
                                   (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q278)
                                 have q852 := Oom.fuse_cancel _ _ _ _ _ _ q72 q847 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q853 := Oom.fuse_both _ _ _ _ _ _ q852 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                 have q854 := Oom.fuse_pos _ _ _ _ _ _ q853 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q851)
                                 have q855 := Oom.fuse_left _ _ _ _ _ _ q67 q847 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q856 := Oom.L (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : Key q3.A E.w E.b) => s.hi.val) + OfNat.ofNat (nat_lit 1)))
                                 have q857 := Oom.fuse_cancel _ _ _ _ _ _ q855 q856 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q858 := Oom.fuse_both _ _ _ _ _ _ q857 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q859 := Oom.fuse_neg _ _ _ _ _ _ q858 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q854
                                 have q860 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q856 (Oom.dot (Int.ofNat 1) q847 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q859
                                 have q861 := Oom.fuse_cancel _ _ _ _ _ _ q72 q856 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q862 := Oom.fuse_both _ _ _ _ _ _ q861 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                 have q863 := Oom.fuse_pos _ _ _ _ _ _ q862 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q860)
                                 have q864 := Oom.fuse_left _ _ _ _ _ _ q67 q856 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q865 := Oom.fuse_cancel _ _ _ _ _ _ q864 (Oom.L (span fun (s : Key q3.A E.w E.b) => s.hi.val)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q866 := Oom.fuse_both _ _ _ _ _ _ q865 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q867 := Oom.fuse_neg _ _ _ _ _ _ q866 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q863
                                 have q868 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (span fun (s : Key q3.A E.w E.b) => s.hi.val)) (Oom.dot (Int.ofNat
                                   (nat_lit 1)) q856 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q867
                                 have q869 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L (span fun (s : Key q3.A E.w E.b) => s.hi.val)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q870 := Oom.fuse_both _ _ _ _ _ _ q869 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                 have q871 := Oom.fuse_pos _ _ _ _ _ _ q870 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q868)
                                 have q872 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L (span fun (s : Key q3.A E.w E.b) => s.hi.val)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q873 := Oom.fuse_cancel _ _ _ _ _ _ q872 q724 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q874 := Oom.fuse_both _ _ _ _ _ _ q873 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q875 := Oom.fuse_neg _ _ _ _ _ _ q874 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q871
                                 have q876 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q724 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (span fun (s : Key q3.A E.w E.b) =>
                                   s.lo.val)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q724 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (span fun (s : Key q3.A E.w E.b) =>
                                   s.hi.val)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q13)) q822 q875
                                 have q877 := Oom.fuse_left _ _ _ _ _ _ q72 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q878 := Oom.fuse_cancel _ _ _ _ _ _ q877 q724 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q879 := Oom.fuse_both _ _ _ _ _ _ q878 Oom.dotU (Int.negSucc 5) (Int.ofNat 2) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                 have q880 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q881 := Oom.fuse_both _ _ _ _ _ _ q880 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                 have q882 := Oom.fuse_pos _ _ _ _ _ _ q881 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 16 rfl 4 (@Eq.refl Bool true)))
                                 have q883 := Oom.fuse_pos _ _ _ _ _ _ q879 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q882 (Oom.FM.Forward.toHolds _ _ q876)
                                 have q884 := Oom.fuse_neg _ _ _ _ _ _ q731 rfl rfl rfl false false q883
                                 have q885 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 507)
                                 have q886 := Oom.fuse_cancel _ _ _ _ _ _ q885 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q887 := Oom.fuse_both _ _ _ _ _ _ q886 Oom.dotU (Int.negSucc 6) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q888 := Oom.fuse_pos _ _ _ _ _ _ q887 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q169
                                 have q889 := Oom.fuse_cancel _ _ _ _ _ _ q67 q723 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q890 := Oom.fuse_both _ _ _ _ _ _ q889 Oom.dotU (Int.negSucc 0) (Int.ofNat 6) (Int.negSucc 6) rfl
                                 have q891 := Oom.fuse_neg _ _ _ _ _ _ q890 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q888
                                 have q892 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q727 q884 q891)
                                 have q893 := Oom.fuse_cancel _ _ _ _ _ _ q72 q723 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q894 := Oom.fuse_both _ _ _ _ _ _ q893 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                                 have q895 := Oom.fuse_pos _ _ _ _ _ _ q894 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q892
                                 have q896 := Oom.fuse_left _ _ _ _ _ _ q67 q723 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q897 := Oom.L q15
                                 have q898 := Oom.fuse_cancel _ _ _ _ _ _ q896 q897 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q899 := Oom.fuse_both _ _ _ _ _ _ q898 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                 have q900 := Oom.fuse_neg _ _ _ _ _ _ q899 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q895
                                 have q901 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0 + (0 + 0 + 0)))
                                 have q902 := Oom.fuse_left _ _ _ _ _ _ q36 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q903 := Oom.fuse_cancel _ _ _ _ _ _ q902 (Oom.L (0 + 0 + 0 + (0 + 0 + 0))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q904 := Oom.fuse_both _ _ _ _ _ _ q903 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q905 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                 have q906 := Oom.fuse_pos _ _ _ _ _ _ q905 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q397)
                                 have q907 := Oom.fuse_neg _ _ _ _ _ _ q904 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q906
                                 have q908 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0 + (0 + 0 + 0))) (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + 0)) Oom.dotZ)))) _ _
                                   (And.right (And.right q901)) q907 (@Oom.FM.Forward.constImp _ _ q400)
                                 have q909 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L (0 + 0 + 0 + (0 + 0 + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q910 := Oom.fuse_both _ _ _ _ _ _ q909 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q911 := Oom.fuse_pos _ _ _ _ _ _ q910 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q908)
                                 have q912 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) q897 (Oom.dot (Int.ofNat 1) q37 Oom.dotZ)))) _ q911
                                 have q913 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q897 (Oom.dot (Int.ofNat 1) q723 Oom.dotZ)))) _ _ q721 q900 q912
                                 have q914 := Oom.fuse_cancel _ _ _ _ _ _ q72 q897 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q915 := Oom.fuse_both _ _ _ _ _ _ q914 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                                 have q916 := Oom.fuse_pos _ _ _ _ _ _ q915 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q913)
                                 have q917 := Oom.fuse_left _ _ _ _ _ _ q67 q897 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q918 := Oom.L q16
                                 have q919 := Oom.fuse_cancel _ _ _ _ _ _ q917 q918 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q920 := Oom.fuse_both _ _ _ _ _ _ q919 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                 have q921 := Oom.fuse_neg _ _ _ _ _ _ q920 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q916
                                 have q922 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q918 (Oom.dot (Int.ofNat 1) q897 Oom.dotZ)))) _ _ (And.right q720) q921
                                   (@Oom.FM.Forward.constImp _ _ q384)
                                 have q923 := Oom.fuse_cancel _ _ _ _ _ _ q465 q918 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q924 := Oom.fuse_both _ _ _ _ _ _ q923 Oom.dotU (Int.negSucc 16) (Int.ofNat 6) (Int.negSucc 10) rfl
                                 have q925 := Oom.fuse_pos _ _ _ _ _ _ q924 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q719 (Oom.FM.Forward.toHolds _ _ q922)
                                 have q926 := Oom.fuse_left _ _ _ _ _ _ q106 q918 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q927 := Oom.L q25
                                 have q928 := Oom.fuse_cancel _ _ _ _ _ _ q926 q927 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q929 := Oom.fuse_both _ _ _ _ _ _ q928 Oom.dotU (Int.ofNat 1) (Int.ofNat 18) (Int.negSucc 16) (@Eq.refl ℤ (Int.negSucc 16))
                                 have q930 := Oom.fuse_neg _ _ _ _ _ _ q929 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q925
                                 let q932 := Oom.L q24
                                 let q933 := Oom.L q23
                                 let q934 := Oom.L q20
                                 let q935 := Oom.dot (Int.ofNat 1) q934 Oom.dotZ
                                 have q938 := fun (q931 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q932 (Oom.dot (Int.ofNat 1) q933 q935)))) (q936 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q932 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q24)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q932 _ _ _
                                   (@Oom.Order.step _ _ q934 q933 _ q935 rfl) rfl) q931) q936
                                 have q939 := Oom.fuse_left _ _ _ _ _ _ q106 q934 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q940 := Oom.fuse_left _ _ _ _ _ _ q939 q933 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q941 := Oom.fuse_cancel _ _ _ _ _ _ q940 q932 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q942 := Oom.fuse_both _ _ _ _ _ _ q941 Oom.dotU (Int.ofNat 0) (Int.ofNat 17) (Int.negSucc 16) (@Eq.refl ℤ (Int.negSucc 16))
                                 let q943 := peak fun (s : Key q3.A E.w E.b) => q19
                                 let q944 := Nat.clog 2 q943
                                 let q945 := max q944 (Nat.clog 2 1)
                                 have q946 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q945 + 1)))
                                 have q948 := peak_le (fun (q947 : Key q3.A E.w E.b) => Nat.le_refl q19)
                                 let q949 := Nat.clog 2 q17
                                 let q950 := Nat.clog 2 q18
                                 have q951 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q949 + q950))
                                 have q952 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L q17) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q953 := Oom.fuse_both _ _ _ _ _ _ q952 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q954 := Oom.fuse_neg _ _ _ _ _ _ q953 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q76
                                 have q955 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q17) q78))) _ (Oom.Laws.L_leRow _ _ (basedenom E)) q954
                                 have q956 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L q17) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q957 := Oom.fuse_both _ _ _ _ _ _ q956 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q958 := Oom.fuse_pos _ _ _ _ _ _ q957 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q955)
                                 have q959 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L q17) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q960 := Oom.fuse_cancel _ _ _ _ _ _ q959 (Oom.L q949) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q961 := Oom.fuse_both _ _ _ _ _ _ q960 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q962 := Oom.fuse_neg _ _ _ _ _ _ q961 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q958
                                 have q963 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q949) (Oom.dot (Int.ofNat 1) (Oom.L q17) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                   (Oom.C.self q17)) q962
                                 have q964 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L q949) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q965 := Oom.fuse_both _ _ _ _ _ _ q964 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q966 := Oom.fuse_pos _ _ _ _ _ _ q965 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q963)
                                 let q967 := Oom.L (q949 + q950)
                                 have q968 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L q949) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q969 := Oom.fuse_cancel _ _ _ _ _ _ q968 q967 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q970 := Oom.fuse_both _ _ _ _ _ _ q969 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q971 := Oom.fuse_neg _ _ _ _ _ _ q970 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q966
                                 have q972 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.L q18) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q973 := Oom.fuse_both _ _ _ _ _ _ q972 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q974 := Oom.fuse_neg _ _ _ _ _ _ q973 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q76
                                 have q975 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q18) q78))) _ (Oom.Laws.L_leRow _ _ (baseN E)) q974
                                 have q976 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L q18) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q977 := Oom.fuse_both _ _ _ _ _ _ q976 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q978 := Oom.fuse_pos _ _ _ _ _ _ q977 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q975)
                                 have q979 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L q18) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q980 := Oom.fuse_cancel _ _ _ _ _ _ q979 (Oom.L q950) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q981 := Oom.fuse_both _ _ _ _ _ _ q980 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q982 := Oom.fuse_neg _ _ _ _ _ _ q981 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q978
                                 have q983 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q950) (Oom.dot (Int.ofNat 1) (Oom.L q18) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                   (Oom.C.self q18)) q982
                                 have q984 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L q950) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q985 := Oom.fuse_both _ _ _ _ _ _ q984 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q986 := Oom.fuse_pos _ _ _ _ _ _ q985 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q983)
                                 have q987 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L q950) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q988 := Oom.fuse_cancel _ _ _ _ _ _ q987 q967 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q989 := Oom.fuse_both _ _ _ _ _ _ q988 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q990 := Oom.fuse_neg _ _ _ _ _ _ q989 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q986
                                 have q991 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q967 (Oom.dot (Int.ofNat 1) (Oom.L q949) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                   (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q967 (Oom.dot (Int.ofNat 1) (Oom.L q950) Oom.dotZ)))) _ (And.left q951) q971 q990
                                 have q992 := Oom.fuse_cancel _ _ _ _ _ _ q72 q967 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q993 := Oom.fuse_both _ _ _ _ _ _ q992 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                 have q994 := Oom.fuse_pos _ _ _ _ _ _ q993 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q991)
                                 have q995 := Oom.fuse_left _ _ _ _ _ _ q67 q967 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q996 := Nat.clog 2 q19
                                 let q997 := Oom.L q996
                                 have q998 := Oom.fuse_cancel _ _ _ _ _ _ q995 q997 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q999 := Oom.fuse_both _ _ _ _ _ _ q998 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q1000 := Oom.fuse_neg _ _ _ _ _ _ q999 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q994
                                 have q1001 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q997 (Oom.dot (Int.ofNat 1) q967 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul q17 q18)) q1000
                                 have q1002 := Oom.fuse_cancel _ _ _ _ _ _ q72 q997 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1003 := Oom.fuse_both _ _ _ _ _ _ q1002 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                 have q1004 := Oom.fuse_pos _ _ _ _ _ _ q1003 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1001)
                                 have q1005 := Oom.fuse_left _ _ _ _ _ _ q67 q997 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1006 := Oom.L q944
                                 have q1007 := Oom.fuse_cancel _ _ _ _ _ _ q1005 q1006 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1008 := Oom.fuse_both _ _ _ _ _ _ q1007 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q1009 := Oom.fuse_neg _ _ _ _ _ _ q1008 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1004
                                 let q1010 := Oom.dot (Int.ofNat 1) q997 Oom.dotZ
                                 have q1011 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1006 q1010))) _ (Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ q948)) q1009
                                 have q1012 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1006 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1013 := Oom.fuse_both _ _ _ _ _ _ q1012 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                 have q1014 := Oom.fuse_pos _ _ _ _ _ _ q1013 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1011)
                                 have q1015 := Oom.fuse_left _ _ _ _ _ _ q67 q1006 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1016 := Oom.L q945
                                 have q1017 := Oom.fuse_cancel _ _ _ _ _ _ q1015 q1016 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1018 := Oom.fuse_both _ _ _ _ _ _ q1017 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q1019 := Oom.fuse_neg _ _ _ _ _ _ q1018 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1014
                                 have q1020 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1016 (Oom.dot (Int.ofNat 1) q1006 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q1016 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q945)) q1019 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                                   (@Oom.fuse_cancel _ _ _ _ _ _ q221 q1016 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q264)
                                 have q1021 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1016 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1022 := Oom.fuse_both _ _ _ _ _ _ q1021 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                 have q1023 := Oom.fuse_pos _ _ _ _ _ _ q1022 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1020)
                                 have q1024 := Oom.fuse_left _ _ _ _ _ _ q67 q1016 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1025 := Oom.L (q945 + 1)
                                 have q1026 := Oom.fuse_cancel _ _ _ _ _ _ q1024 q1025 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1027 := Oom.fuse_both _ _ _ _ _ _ q1026 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q1028 := Oom.fuse_neg _ _ _ _ _ _ q1027 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1023
                                 have q1029 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1025 (Oom.dot (Int.ofNat 1) q1016 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q1025 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q946 q1028 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q177 q1025 _ _ (@Eq.refl ℤ
                                   (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q278)
                                 have q1030 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1025 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1031 := Oom.fuse_both _ _ _ _ _ _ q1030 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                 have q1032 := Oom.fuse_pos _ _ _ _ _ _ q1031 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1029)
                                 have q1033 := Oom.fuse_left _ _ _ _ _ _ q67 q1025 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1034 := Oom.L (Nat.clog 2 (q943 + 1))
                                 have q1035 := Oom.fuse_cancel _ _ _ _ _ _ q1033 q1034 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1036 := Oom.fuse_both _ _ _ _ _ _ q1035 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q1037 := Oom.fuse_neg _ _ _ _ _ _ q1036 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1032
                                 have q1038 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1034 (Oom.dot (Int.ofNat 1) q1025 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q1037
                                 have q1039 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1034 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1040 := Oom.fuse_both _ _ _ _ _ _ q1039 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                 have q1041 := Oom.fuse_pos _ _ _ _ _ _ q1040 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1038)
                                 have q1042 := Oom.fuse_left _ _ _ _ _ _ q67 q1034 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1043 := Oom.fuse_cancel _ _ _ _ _ _ q1042 q934 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1044 := Oom.fuse_both _ _ _ _ _ _ q1043 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q1045 := Oom.fuse_neg _ _ _ _ _ _ q1044 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1041
                                 have q1046 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q934 (Oom.dot (Int.ofNat 1) q1034 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q20 _
                                   (@Oom.eq_le q20 _ rfl)) q1045
                                 have q1047 := Oom.fuse_cancel _ _ _ _ _ _ q72 q934 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1048 := Oom.fuse_both _ _ _ _ _ _ q1047 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                 have q1049 := Oom.fuse_pos _ _ _ _ _ _ q1048 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1046)
                                 let q1051 := Oom.L q22
                                 have q1054 := fun (q1050 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q933 (Oom.dot (Int.ofNat 1) q1051 (Oom.dot (Int.ofNat 1) (Oom.L (shield 2048)) Oom.dotZ)))))
                                   (q1052 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q933 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q23)) (@Oom.Order.restore _ _ _ _
                                   (@Oom.Order.ins _ q933 _ _ _ (@Oom.Order.step _ _ _ q1051 _ _ rfl) rfl) q1050) q1052
                                 have q1055 := Oom.fuse_left _ _ _ _ _ _ q67 (Oom.L (shield 2048)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1056 := Oom.fuse_left _ _ _ _ _ _ q1055 q1051 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1057 := Oom.fuse_cancel _ _ _ _ _ _ q1056 q933 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1058 := Oom.fuse_both _ _ _ _ _ _ q1057 Oom.dotU (Int.ofNat 0) (Int.ofNat 15) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
                                 have q1059 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L (shield 2048)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1060 := Oom.fuse_both _ _ _ _ _ _ q1059 Oom.dotU (Int.negSucc 10) (Int.ofNat 11) (Int.ofNat 0) rfl
                                 have q1061 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 2048)) Oom.dotZ)) (Oom.Laws.L_num_up _ _ (shield_eq 2048) 11 rfl)
                                 have q1062 := Oom.fuse_pos _ _ _ _ _ _ q1060 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1061
                                 have q1063 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q21))
                                 have q1064 := Oom.fuse_left _ _ _ _ _ _ q67 q934 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1065 := Oom.L q21
                                 have q1066 := Oom.fuse_cancel _ _ _ _ _ _ q1064 q1065 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1067 := Oom.fuse_both _ _ _ _ _ _ q1066 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q1068 := Oom.fuse_neg _ _ _ _ _ _ q1067 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1049
                                 have q1069 := Oom.fuse_cancel _ _ _ _ _ _ q177 q1065 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1070 := Oom.fuse_both _ _ _ _ _ _ q1069 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q1071 := Oom.fuse_neg _ _ _ _ _ _ q1070 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q176
                                 have q1072 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1065 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q1065 q935))) _ q1063 q1071 q1068
                                 have q1073 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1065 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1074 := Oom.fuse_both _ _ _ _ _ _ q1073 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                 have q1075 := Oom.fuse_pos _ _ _ _ _ _ q1074 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1072)
                                 have q1076 := Oom.fuse_left _ _ _ _ _ _ q67 q1065 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1077 := Oom.fuse_cancel _ _ _ _ _ _ q1076 q1051 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1078 := Oom.fuse_both _ _ _ _ _ _ q1077 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q1079 := Oom.fuse_neg _ _ _ _ _ _ q1078 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1075
                                 let q1080 := Nat.clog (OfNat.ofNat (nat_lit 2)) (peak fun (s : Key q3.A E.w E.b) => s.lo.val + s.hi.val)
                                 let q1081 := max q1080 (Nat.clog 2 1)
                                 have q1082 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1081 + 1)))
                                 have q1086 := fun (q1083 : Key q3.A E.w E.b) => have q1084 := (Nat.le_trans (Nat.le_of_lt (@Oom.fin_lt q12 q1083.lo)) (Nat.le_refl q12) :); have q1085 := (Nat.le_trans (Nat.le_of_lt
                                   (@Oom.fin_lt q12 q1083.hi)) (Nat.le_refl q12) :); (Oom.Push.add _ _ _ _ q1084 q1085 :)
                                 have q1087 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q1086))
                                 let q1088 := max q767 q767
                                 have q1089 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1088 + 1)))
                                 let q1090 := Oom.L q1088
                                 let q1091 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1090 q779)
                                 have q1092 := Oom.fuse_cancel _ _ _ _ _ _ q775 q1090 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1093 := Oom.fuse_both _ _ _ _ _ _ q1092 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q1094 := Oom.fuse_neg _ _ _ _ _ _ q1093 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q774
                                 have q1095 := Oom.FM.Forward.lift2 (Oom.Miss false q1091) (Oom.Miss false q1091) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1088)) q1094 q1094
                                 have q1096 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1090 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1097 := Oom.fuse_both _ _ _ _ _ _ q1096 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                 have q1098 := Oom.fuse_pos _ _ _ _ _ _ q1097 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1095)
                                 have q1099 := Oom.fuse_left _ _ _ _ _ _ q67 q1090 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1100 := Oom.L (q1088 + 1)
                                 have q1101 := Oom.fuse_cancel _ _ _ _ _ _ q1099 q1100 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1102 := Oom.fuse_both _ _ _ _ _ _ q1101 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q1103 := Oom.fuse_neg _ _ _ _ _ _ q1102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1098
                                 have q1104 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1100 (Oom.dot (Int.ofNat 1) q1090 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q1100 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q1089 q1103 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q177 q1100 _ _ (@Eq.refl ℤ
                                   (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q278)
                                 have q1105 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1100 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1106 := Oom.fuse_both _ _ _ _ _ _ q1105 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                 have q1107 := Oom.fuse_pos _ _ _ _ _ _ q1106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1104)
                                 have q1108 := Oom.fuse_left _ _ _ _ _ _ q67 q1100 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1109 := q12 + q12
                                 let q1110 := Nat.clog 2 q1109
                                 let q1111 := Oom.L q1110
                                 have q1112 := Oom.fuse_cancel _ _ _ _ _ _ q1108 q1111 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1113 := Oom.fuse_both _ _ _ _ _ _ q1112 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q1114 := Oom.fuse_neg _ _ _ _ _ _ q1113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1107
                                 have q1115 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1111 (Oom.dot (Int.ofNat 1) q1100 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                   (@Oom.C.add q12 q12)) q1114
                                 have q1116 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1111 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1117 := Oom.fuse_both _ _ _ _ _ _ q1116 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                 have q1118 := Oom.fuse_pos _ _ _ _ _ _ q1117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1115)
                                 have q1119 := Oom.fuse_left _ _ _ _ _ _ q67 q1111 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1120 := Oom.L q1080
                                 have q1121 := Oom.fuse_cancel _ _ _ _ _ _ q1119 q1120 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1122 := Oom.fuse_both _ _ _ _ _ _ q1121 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q1123 := Oom.fuse_neg _ _ _ _ _ _ q1122 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1118
                                 let q1124 := Oom.dot (Int.ofNat 1) q1111 Oom.dotZ
                                 have q1125 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1120 q1124))) _ q1087 q1123
                                 have q1126 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1120 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1127 := Oom.fuse_both _ _ _ _ _ _ q1126 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                 have q1128 := Oom.fuse_pos _ _ _ _ _ _ q1127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1125)
                                 have q1129 := Oom.fuse_left _ _ _ _ _ _ q67 q1120 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1130 := Oom.L q1081
                                 have q1131 := Oom.fuse_cancel _ _ _ _ _ _ q1129 q1130 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1132 := Oom.fuse_both _ _ _ _ _ _ q1131 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q1133 := Oom.fuse_neg _ _ _ _ _ _ q1132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1128
                                 have q1134 := Oom.fuse_cancel _ _ _ _ _ _ q221 q1130 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1135 := Oom.fuse_both _ _ _ _ _ _ q1134 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q1136 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 2) rfl
                                 have q1137 := Oom.fuse_pos _ _ _ _ _ _ q1136 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q621 (Oom.FM.Forward.toHolds _ _ q217)
                                 have q1138 := Oom.fuse_neg _ _ _ _ _ _ q1135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1137
                                 have q1139 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1130 (Oom.dot (Int.ofNat 1) q1120 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q1130 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1081)) q1133 q1138
                                 have q1140 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1130 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1141 := Oom.fuse_both _ _ _ _ _ _ q1140 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                 have q1142 := Oom.fuse_pos _ _ _ _ _ _ q1141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1139)
                                 have q1143 := Oom.fuse_left _ _ _ _ _ _ q67 q1130 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1144 := Oom.L (q1081 + 1)
                                 have q1145 := Oom.fuse_cancel _ _ _ _ _ _ q1143 q1144 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1146 := Oom.fuse_both _ _ _ _ _ _ q1145 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q1147 := Oom.fuse_neg _ _ _ _ _ _ q1146 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1142
                                 have q1148 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1144 (Oom.dot (Int.ofNat 1) q1130 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q1144 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q1082 q1147 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q177 q1144 _ _ (@Eq.refl ℤ
                                   (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q176)
                                 have q1149 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1144 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1150 := Oom.fuse_both _ _ _ _ _ _ q1149 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                 have q1151 := Oom.fuse_pos _ _ _ _ _ _ q1150 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1148)
                                 have q1152 := Oom.fuse_left _ _ _ _ _ _ q67 q1144 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1153 := Oom.L (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : Key q3.A E.w E.b) => s.lo.val + s.hi.val) + OfNat.ofNat (nat_lit 1)))
                                 have q1154 := Oom.fuse_cancel _ _ _ _ _ _ q1152 q1153 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1155 := Oom.fuse_both _ _ _ _ _ _ q1154 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q1156 := Oom.fuse_neg _ _ _ _ _ _ q1155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1151
                                 have q1157 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1153 (Oom.dot (Int.ofNat 1) q1144 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q1156
                                 have q1158 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1153 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1159 := Oom.fuse_both _ _ _ _ _ _ q1158 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                 have q1160 := Oom.fuse_pos _ _ _ _ _ _ q1159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1157)
                                 have q1161 := Oom.fuse_left _ _ _ _ _ _ q67 q1153 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1162 := Oom.L (span fun (s : Key q3.A E.w E.b) => s.lo.val + s.hi.val)
                                 have q1163 := Oom.fuse_cancel _ _ _ _ _ _ q1161 q1162 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1164 := Oom.fuse_both _ _ _ _ _ _ q1163 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q1165 := Oom.fuse_neg _ _ _ _ _ _ q1164 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1160
                                 have q1166 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1162 (Oom.dot (Int.ofNat 1) q1153 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                   (@Oom.eq_le _ _ rfl)) q1165
                                 have q1167 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1162 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1168 := Oom.fuse_both _ _ _ _ _ _ q1167 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                 have q1169 := Oom.fuse_pos _ _ _ _ _ _ q1168 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1166)
                                 have q1170 := Oom.fuse_left _ _ _ _ _ _ q67 q1162 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1171 := Oom.fuse_cancel _ _ _ _ _ _ q1170 q1051 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1172 := Oom.fuse_both _ _ _ _ _ _ q1171 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q1173 := Oom.fuse_neg _ _ _ _ _ _ q1172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1169
                                 have q1174 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1051 (Oom.dot (Int.ofNat 1) q1065 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q1051 (Oom.dot (Int.ofNat 1) q1162 Oom.dotZ)))) _ (And.left (@Oom.Laws.L_add_up q21 _ q22 rfl)) q1079 q1173
                                 have q1175 := Oom.fuse_left _ _ _ _ _ _ q72 (Oom.L (shield 2048)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1176 := Oom.fuse_cancel _ _ _ _ _ _ q1175 q1051 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1177 := Oom.fuse_both _ _ _ _ _ _ q1176 Oom.dotU (Int.negSucc 14) (Int.ofNat 4) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
                                 have q1178 := Oom.fuse_pos _ _ _ _ _ _ q1177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1062 (Oom.FM.Forward.toHolds _ _ q1174)
                                 have q1179 := Oom.fuse_neg _ _ _ _ _ _ q1058 rfl rfl rfl false false q1178
                                 have q1180 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 516)
                                 have q1181 := Oom.fuse_cancel _ _ _ _ _ _ q1180 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1182 := Oom.fuse_both _ _ _ _ _ _ q1181 Oom.dotU (Int.negSucc 15) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q1183 := Oom.fuse_pos _ _ _ _ _ _ q1182 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q169
                                 have q1184 := Oom.fuse_cancel _ _ _ _ _ _ q67 q933 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1185 := Oom.fuse_both _ _ _ _ _ _ q1184 Oom.dotU (Int.negSucc 0) (Int.ofNat 15) (Int.negSucc 15) rfl
                                 have q1186 := Oom.fuse_neg _ _ _ _ _ _ q1185 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1183
                                 have q1187 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1054 q1179 q1186)
                                 have q1188 := Oom.fuse_left _ _ _ _ _ _ q465 q934 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1189 := Oom.fuse_cancel _ _ _ _ _ _ q1188 q933 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1190 := Oom.fuse_both _ _ _ _ _ _ q1189 Oom.dotU (Int.negSucc 16) (Int.ofNat 15) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q1191 := Oom.fuse_pos _ _ _ _ _ _ q1190 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1049 q1187
                                 have q1192 := Oom.fuse_neg _ _ _ _ _ _ q942 rfl rfl rfl false false q1191
                                 have q1193 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 509)
                                 have q1194 := Oom.fuse_cancel _ _ _ _ _ _ q1193 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1195 := Oom.fuse_both _ _ _ _ _ _ q1194 Oom.dotU (Int.negSucc 8) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q1196 := Oom.fuse_pos _ _ _ _ _ _ q1195 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q169
                                 have q1197 := Oom.fuse_cancel _ _ _ _ _ _ q139 q932 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1198 := Oom.fuse_both _ _ _ _ _ _ q1197 Oom.dotU (Int.negSucc 0) (Int.ofNat 17) (Int.negSucc 8) rfl
                                 have q1199 := Oom.fuse_neg _ _ _ _ _ _ q1198 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1196
                                 have q1200 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q938 q1192 q1199)
                                 have q1201 := Oom.fuse_cancel _ _ _ _ _ _ q128 q932 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1202 := Oom.fuse_both _ _ _ _ _ _ q1201 Oom.dotU (Int.negSucc 16) (Int.ofNat 17) (Int.ofNat 0) rfl
                                 have q1203 := Oom.fuse_pos _ _ _ _ _ _ q1202 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1200
                                 have q1204 := Oom.fuse_left _ _ _ _ _ _ q106 q932 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1205 := Oom.fuse_cancel _ _ _ _ _ _ q1204 q927 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1206 := Oom.fuse_both _ _ _ _ _ _ q1205 Oom.dotU (Int.ofNat 1) (Int.ofNat 18) (Int.negSucc 16) (@Eq.refl ℤ (Int.negSucc 16))
                                 have q1207 := Oom.fuse_neg _ _ _ _ _ _ q1206 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1203
                                 have q1208 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q927 (Oom.dot (Int.ofNat 1) q918 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q927 (Oom.dot (Int.ofNat 1) q932 Oom.dotZ)))) _ q715 q930 q1207
                                 have q1209 := Oom.fuse_cancel _ _ _ _ _ _ q128 q927 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1210 := Oom.fuse_both _ _ _ _ _ _ q1209 Oom.dotU (Int.negSucc 17) (Int.ofNat 18) (Int.ofNat 0) rfl
                                 have q1211 := Oom.fuse_pos _ _ _ _ _ _ q1210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1208)
                                 have q1212 := Oom.fuse_left _ _ _ _ _ _ q106 q927 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1213 := Oom.L q26
                                 have q1214 := Oom.fuse_cancel _ _ _ _ _ _ q1212 q1213 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1215 := Oom.fuse_both _ _ _ _ _ _ q1214 Oom.dotU (Int.ofNat 0) (Int.ofNat 18) (Int.negSucc 17) (@Eq.refl ℤ (Int.negSucc 17))
                                 have q1216 := Oom.fuse_neg _ _ _ _ _ _ q1215 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1211
                                 have q1217 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1213 (Oom.dot (Int.ofNat 1) q927 Oom.dotZ)))) _ _ (And.left q714) q1216
                                   (@Oom.FM.Forward.constImp _ _ q384)
                                 have q1218 := Oom.fuse_cancel _ _ _ _ _ _ q63 q1213 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1219 := Oom.fuse_both _ _ _ _ _ _ q1218 Oom.dotU (Int.negSucc 36) (Int.ofNat 18) (Int.negSucc 18) rfl
                                 have q1220 := Oom.fuse_pos _ _ _ _ _ _ q1219 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q713 (Oom.FM.Forward.toHolds _ _ q1217)
                                 have q1221 := Oom.fuse_left _ _ _ _ _ _ q38 q1213 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1222 := Oom.fuse_cancel _ _ _ _ _ _ q1221 q39 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1223 := Oom.fuse_both _ _ _ _ _ _ q1222 Oom.dotU (Int.ofNat 1) (Int.ofNat 38) (Int.negSucc 36) (@Eq.refl ℤ (Int.negSucc 36))
                                 have q1224 := Oom.fuse_neg _ _ _ _ _ _ q1223 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1220
                                 have q1225 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q39 (Oom.dot (Int.ofNat 1) q447 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q39 (Oom.dot (Int.ofNat 1) q1213 Oom.dotZ)))) _ q47 q709 q1224
                                 have q1226 := Oom.fuse_pos _ _ _ _ _ _ q46 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1225)
                                 have q1227 := Oom.fuse_neg _ _ _ _ _ _ q42 rfl rfl rfl false false q1226
                                 let q1229 := Oom.L q32
                                 let q1230 := Oom.L q31
                                 have q1233 := fun (q1228 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1229 (Oom.dot (Int.ofNat 1) q1230 (Oom.dot (Int.ofNat 1) (Oom.L 1024) Oom.dotZ))))) (q1231 : Oom.Miss false
                                   (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1229 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q32)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1229 _ _ _
                                   (@Oom.Order.step _ _ _ q1230 _ _ rfl) rfl) q1228) q1231
                                 have q1234 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q31))
                                 have q1235 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q29))
                                 let q1236 := peak fun (s : Key q3.A E.w E.b) => Int.natAbs (∑ a : q3.A, Nat.cast (s.width a).val * Market.coin q3 a)
                                 let q1237 := Nat.clog 2 q1236
                                 let q1238 := max q1237 (Nat.clog 2 1)
                                 have q1239 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1238 + 1)))
                                 have q1250 := fun (q1240 : Key q3.A E.w E.b) => have q1247 := (fun (q1241 : q3.A) => have q1242 := (Oom.eq_le _ _ (Int.natAbs_natCast ((q1240.width q1241).val)) :); have q1243 := (Nat.le_of_lt
                                   (@Oom.fin_lt q4 (q1240.width q1241)) :); have q1244 := (Nat.le_trans q1242 (Nat.le_trans q1243 (Nat.le_refl q4)) :); have q1245 := (Nat.le_trans (baseCoin E q1241) (Nat.le_refl q68) :); (Nat.le_trans
                                   (@Oom.eq_le _ _ (@Int.natAbs_mul _ _)) (Oom.Push.mul _ _ _ _ q1244 q1245) :) :); have q1248 := (Oom.Push.mul _ _ _ _ (Nat.le_refl q50) (peak_le q1247) :); (Nat.le_trans (@Cost.sum_abs _ _ _) (Nat.le_trans
                                   (@Oom.sum_bound _ _ _) q1248) :)
                                 have q1251 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q1250))
                                 let q1252 := Oom.L q1237
                                 have q1253 := Oom.fuse_cancel _ _ _ _ _ _ q585 q1252 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1254 := Oom.fuse_both _ _ _ _ _ _ q1253 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q1255 := Oom.fuse_neg _ _ _ _ _ _ q1254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q584
                                 have q1256 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1252 q590))) _ q1251 q1255
                                 have q1257 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1252 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1258 := Oom.fuse_both _ _ _ _ _ _ q1257 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                 have q1259 := Oom.fuse_pos _ _ _ _ _ _ q1258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1256)
                                 have q1260 := Oom.fuse_left _ _ _ _ _ _ q67 q1252 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1261 := Oom.L q1238
                                 have q1262 := Oom.fuse_cancel _ _ _ _ _ _ q1260 q1261 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1263 := Oom.fuse_both _ _ _ _ _ _ q1262 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q1264 := Oom.fuse_neg _ _ _ _ _ _ q1263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1259
                                 have q1265 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1261 (Oom.dot (Int.ofNat 1) q1252 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q1261 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1238)) q1264 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                                   (@Oom.fuse_cancel _ _ _ _ _ _ q221 q1261 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q605)
                                 have q1266 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1261 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1267 := Oom.fuse_both _ _ _ _ _ _ q1266 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                 have q1268 := Oom.fuse_pos _ _ _ _ _ _ q1267 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1265)
                                 have q1269 := Oom.fuse_left _ _ _ _ _ _ q67 q1261 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1270 := Oom.L (q1238 + 1)
                                 have q1271 := Oom.fuse_cancel _ _ _ _ _ _ q1269 q1270 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1272 := Oom.fuse_both _ _ _ _ _ _ q1271 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q1273 := Oom.fuse_neg _ _ _ _ _ _ q1272 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1268
                                 have q1274 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1270 (Oom.dot (Int.ofNat 1) q1261 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q1270 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q1239 q1273 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q177 q1270 _ _ (@Eq.refl ℤ
                                   (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q623)
                                 have q1275 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1270 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1276 := Oom.fuse_both _ _ _ _ _ _ q1275 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                 have q1277 := Oom.fuse_pos _ _ _ _ _ _ q1276 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1274)
                                 have q1278 := Oom.fuse_left _ _ _ _ _ _ q67 q1270 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1279 := Oom.L (Nat.clog 2 (q1236 + 1))
                                 have q1280 := Oom.fuse_cancel _ _ _ _ _ _ q1278 q1279 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1281 := Oom.fuse_both _ _ _ _ _ _ q1280 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                 have q1282 := Oom.fuse_neg _ _ _ _ _ _ q1281 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1277
                                 have q1283 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1279 (Oom.dot (Int.ofNat 1) q1270 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q1282
                                 have q1284 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1279 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1285 := Oom.fuse_both _ _ _ _ _ _ q1284 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                 have q1286 := Oom.fuse_pos _ _ _ _ _ _ q1285 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1283)
                                 have q1287 := Oom.fuse_left _ _ _ _ _ _ q67 q1279 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1288 := Oom.L (span fun (s : Key q3.A E.w E.b) => Int.natAbs (∑ a : q3.A, Nat.cast (s.width a).val * Market.coin q3 a))
                                 have q1289 := Oom.fuse_cancel _ _ _ _ _ _ q1287 q1288 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1290 := Oom.fuse_both _ _ _ _ _ _ q1289 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                 have q1291 := Oom.fuse_neg _ _ _ _ _ _ q1290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1286
                                 have q1292 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1288 (Oom.dot (Int.ofNat 1) q1279 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                   (@Oom.eq_le _ _ rfl)) q1291
                                 have q1293 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1288 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1294 := Oom.fuse_both _ _ _ _ _ _ q1293 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                 have q1295 := Oom.fuse_pos _ _ _ _ _ _ q1294 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1292)
                                 have q1296 := Oom.fuse_left _ _ _ _ _ _ q67 q1288 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1297 := Oom.L q28
                                 have q1298 := Oom.fuse_cancel _ _ _ _ _ _ q1296 q1297 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1299 := Oom.fuse_both _ _ _ _ _ _ q1298 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                 have q1300 := Oom.fuse_neg _ _ _ _ _ _ q1299 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1295
                                 have q1301 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1297 (Oom.dot (Int.ofNat 1) q1288 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q28 _
                                   (@Oom.eq_le q28 _ rfl)) q1300
                                 have q1302 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1297 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1303 := Oom.fuse_both _ _ _ _ _ _ q1302 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                 have q1304 := Oom.fuse_pos _ _ _ _ _ _ q1303 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1301)
                                 have q1305 := Oom.fuse_left _ _ _ _ _ _ q67 q1297 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1306 := Oom.L q29
                                 have q1307 := Oom.fuse_cancel _ _ _ _ _ _ q1305 q1306 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1308 := Oom.fuse_both _ _ _ _ _ _ q1307 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                 have q1309 := Oom.fuse_neg _ _ _ _ _ _ q1308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1304
                                 have q1310 := Oom.fuse_cancel _ _ _ _ _ _ q177 q1306 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1311 := Oom.fuse_both _ _ _ _ _ _ q1310 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                 have q1312 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) rfl
                                 have q1313 := Oom.fuse_pos _ _ _ _ _ _ q1312 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q603 q175
                                 have q1314 := Oom.fuse_neg _ _ _ _ _ _ q1311 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1313
                                 have q1315 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1306 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q1306 (Oom.dot (Int.ofNat 1) q1297 Oom.dotZ)))) _ q1235 q1314 q1309
                                 have q1316 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1306 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1317 := Oom.fuse_both _ _ _ _ _ _ q1316 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                                 have q1318 := Oom.fuse_pos _ _ _ _ _ _ q1317 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1315)
                                 have q1319 := Oom.fuse_left _ _ _ _ _ _ q67 q1306 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1320 := Oom.fuse_cancel _ _ _ _ _ _ q1319 q1230 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1321 := Oom.fuse_both _ _ _ _ _ _ q1320 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                 have q1322 := Oom.fuse_neg _ _ _ _ _ _ q1321 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1318
                                 let q1323 := peak fun (s : Key q3.A E.w E.b) => Int.natAbs (Nat.cast (q19 * (s.lo.val + s.hi.val)))
                                 let q1324 := Nat.clog 2 q1323
                                 let q1325 := max q1324 (Nat.clog 2 1)
                                 have q1326 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1325 + 1)))
                                 have q1332 := fun (q1327 : Key q3.A E.w E.b) => have q1328 := (Nat.le_trans (Nat.le_of_lt (@Oom.fin_lt q12 q1327.lo)) (Nat.le_refl q12) :); have q1329 := (Nat.le_trans (Nat.le_of_lt
                                   (@Oom.fin_lt q12 q1327.hi)) (Nat.le_refl q12) :); have q1330 := (Oom.Push.mul _ _ _ _ (Nat.le_refl q19) (Oom.Push.add _ _ _ _ q1328 q1329) :);
                                   (Nat.le_trans (@Oom.eq_le _ _ (@Int.natAbs_natCast _)) q1330 :)
                                 have q1333 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q1332))
                                 let q1334 := Oom.L (q996 + q1110)
                                 have q1335 := Oom.fuse_cancel _ _ _ _ _ _ q1005 q1334 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1336 := Oom.fuse_both _ _ _ _ _ _ q1335 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q1337 := Oom.fuse_both _ _ _ _ _ _ q1002 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1338 := Oom.fuse_pos _ _ _ _ _ _ q1337 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1001)
                                 have q1339 := Oom.fuse_neg _ _ _ _ _ _ q1336 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1338
                                 have q1340 := Oom.fuse_cancel _ _ _ _ _ _ q1119 q1334 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1341 := Oom.fuse_both _ _ _ _ _ _ q1340 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                 have q1342 := Oom.fuse_neg _ _ _ _ _ _ q1341 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1118
                                 have q1343 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1334 q1010))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q1334 q1124))) _ (And.left (@Oom.Laws.L_add_up q996 q1110 _ rfl)) q1339 q1342
                                 have q1344 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1334 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1345 := Oom.fuse_both _ _ _ _ _ _ q1344 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                 have q1346 := Oom.fuse_pos _ _ _ _ _ _ q1345 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1343)
                                 have q1347 := Oom.fuse_left _ _ _ _ _ _ q67 q1334 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1348 := Oom.L (Nat.clog 2 (q19 * q1109))
                                 have q1349 := Oom.fuse_cancel _ _ _ _ _ _ q1347 q1348 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1350 := Oom.fuse_both _ _ _ _ _ _ q1349 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q1351 := Oom.fuse_neg _ _ _ _ _ _ q1350 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1346
                                 have q1352 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1348 (Oom.dot (Int.ofNat 1) q1334 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                   (@Oom.C.mul q19 q1109)) q1351
                                 have q1353 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1348 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1354 := Oom.fuse_both _ _ _ _ _ _ q1353 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                 have q1355 := Oom.fuse_pos _ _ _ _ _ _ q1354 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1352)
                                 have q1356 := Oom.fuse_left _ _ _ _ _ _ q67 q1348 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1357 := Oom.L q1324
                                 have q1358 := Oom.fuse_cancel _ _ _ _ _ _ q1356 q1357 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1359 := Oom.fuse_both _ _ _ _ _ _ q1358 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q1360 := Oom.fuse_neg _ _ _ _ _ _ q1359 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1355
                                 have q1361 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1357 (Oom.dot (Int.ofNat 1) q1348 Oom.dotZ)))) _ q1333 q1360
                                 have q1362 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1357 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1363 := Oom.fuse_both _ _ _ _ _ _ q1362 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                 have q1364 := Oom.fuse_pos _ _ _ _ _ _ q1363 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1361)
                                 have q1365 := Oom.fuse_left _ _ _ _ _ _ q67 q1357 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1366 := Oom.L q1325
                                 have q1367 := Oom.fuse_cancel _ _ _ _ _ _ q1365 q1366 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1368 := Oom.fuse_both _ _ _ _ _ _ q1367 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q1369 := Oom.fuse_neg _ _ _ _ _ _ q1368 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1364
                                 have q1370 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1366 (Oom.dot (Int.ofNat 1) q1357 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q1366 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1325)) q1369 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                                   (@Oom.fuse_cancel _ _ _ _ _ _ q221 q1366 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q605)
                                 have q1371 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1366 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1372 := Oom.fuse_both _ _ _ _ _ _ q1371 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                 have q1373 := Oom.fuse_pos _ _ _ _ _ _ q1372 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1370)
                                 have q1374 := Oom.fuse_left _ _ _ _ _ _ q67 q1366 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1375 := Oom.L (q1325 + 1)
                                 have q1376 := Oom.fuse_cancel _ _ _ _ _ _ q1374 q1375 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1377 := Oom.fuse_both _ _ _ _ _ _ q1376 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                 have q1378 := Oom.fuse_neg _ _ _ _ _ _ q1377 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1373
                                 have q1379 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1375 (Oom.dot (Int.ofNat 1) q1366 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q1375 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q1326 q1378 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q177 q1375 _ _ (@Eq.refl ℤ
                                   (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q623)
                                 have q1380 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1375 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1381 := Oom.fuse_both _ _ _ _ _ _ q1380 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                 have q1382 := Oom.fuse_pos _ _ _ _ _ _ q1381 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1379)
                                 have q1383 := Oom.fuse_left _ _ _ _ _ _ q67 q1375 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1384 := Oom.L (Nat.clog 2 (q1323 + 1))
                                 have q1385 := Oom.fuse_cancel _ _ _ _ _ _ q1383 q1384 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1386 := Oom.fuse_both _ _ _ _ _ _ q1385 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                 have q1387 := Oom.fuse_neg _ _ _ _ _ _ q1386 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1382
                                 have q1388 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1384 (Oom.dot (Int.ofNat 1) q1375 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _)) q1387
                                 have q1389 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1384 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1390 := Oom.fuse_both _ _ _ _ _ _ q1389 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                 have q1391 := Oom.fuse_pos _ _ _ _ _ _ q1390 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1388)
                                 have q1392 := Oom.fuse_left _ _ _ _ _ _ q67 q1384 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1393 := Oom.L (span fun (s : Key q3.A E.w E.b) => Int.natAbs (Nat.cast (q19 * (s.lo.val + s.hi.val))))
                                 have q1394 := Oom.fuse_cancel _ _ _ _ _ _ q1392 q1393 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1395 := Oom.fuse_both _ _ _ _ _ _ q1394 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                 have q1396 := Oom.fuse_neg _ _ _ _ _ _ q1395 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1391
                                 have q1397 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1393 (Oom.dot (Int.ofNat 1) q1384 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                   (@Oom.eq_le _ _ rfl)) q1396
                                 have q1398 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1393 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1399 := Oom.fuse_both _ _ _ _ _ _ q1398 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                 have q1400 := Oom.fuse_pos _ _ _ _ _ _ q1399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1397)
                                 have q1401 := Oom.fuse_left _ _ _ _ _ _ q67 q1393 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q1402 := Oom.L q30
                                 have q1403 := Oom.fuse_cancel _ _ _ _ _ _ q1401 q1402 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1404 := Oom.fuse_both _ _ _ _ _ _ q1403 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                 have q1405 := Oom.fuse_neg _ _ _ _ _ _ q1404 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1400
                                 have q1406 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1402 (Oom.dot (Int.ofNat 1) q1393 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q30 _
                                   (@Oom.eq_le q30 _ rfl)) q1405
                                 have q1407 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1402 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1408 := Oom.fuse_both _ _ _ _ _ _ q1407 Oom.dotU (Int.negSucc 4) (Int.ofNat 4) (Int.negSucc 0) rfl
                                 have q1409 := Oom.fuse_pos _ _ _ _ _ _ q1408 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1406)
                                 have q1410 := Oom.fuse_left _ _ _ _ _ _ q67 q1402 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1411 := Oom.fuse_cancel _ _ _ _ _ _ q1410 q1230 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1412 := Oom.fuse_both _ _ _ _ _ _ q1411 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                 have q1413 := Oom.fuse_neg _ _ _ _ _ _ q1412 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1409
                                 have q1414 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1230 (Oom.dot (Int.ofNat 1) q1306 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q1230 (Oom.dot (Int.ofNat 1) q1402 Oom.dotZ)))) _ q1234 q1322 q1413
                                 have q1415 := Oom.fuse_cancel _ _ _ _ _ _ q669 q1230 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1416 := Oom.fuse_both _ _ _ _ _ _ q1415 Oom.dotU (Int.negSucc 15) (Int.ofNat 6) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                                 have q1417 := Oom.fuse_pos _ _ _ _ _ _ q1416 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q674 (Oom.FM.Forward.toHolds _ _ q1414)
                                 have q1418 := Oom.fuse_left _ _ _ _ _ _ q492 q1230 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1419 := Oom.fuse_cancel _ _ _ _ _ _ q1418 q1229 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1420 := Oom.fuse_both _ _ _ _ _ _ q1419 Oom.dotU (Int.ofNat 0) (Int.ofNat 16) (Int.negSucc 15) (@Eq.refl ℤ (Int.negSucc 15))
                                 have q1421 := Oom.fuse_neg _ _ _ _ _ _ q1420 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1417
                                 have q1422 := Oom.FM.Forward.lift2 _ _ _ q1233 q1421 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q67 q1229 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                                   (Int.negSucc 16))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q680)
                                 have q1423 := Oom.fuse_both _ _ _ _ _ _ q305 q37 (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1424 := Oom.fuse_cancel _ _ _ _ _ _ q1423 q1229 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1425 := Oom.fuse_both _ _ _ _ _ _ q1424 Oom.dotU (Int.negSucc 37) (Int.ofNat 16) (Int.negSucc 10) rfl
                                 have q1426 := Oom.fuse_pos _ _ _ _ _ _ q1425 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q719 (Oom.FM.Forward.toHolds _ _ q1422)
                                 have q1427 := Oom.fuse_left _ _ _ _ _ _ q38 q1229 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1428 := Oom.fuse_cancel _ _ _ _ _ _ q1427 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1429 := Oom.fuse_both _ _ _ _ _ _ q1428 Oom.dotU (Int.ofNat 1) (Int.ofNat 39) (Int.negSucc 37) (@Eq.refl ℤ (Int.negSucc 37))
                                 have q1430 := Oom.fuse_neg _ _ _ _ _ _ q1429 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1426
                                 have q1431 := Oom.fuse_both _ _ _ _ _ _ q43 q37 (Int.ofNat 3) (Int.negSucc 9) (Int.negSucc 6) rfl
                                 have q1432 := Oom.fuse_right _ _ _ _ _ _ q1431 (Oom.L (X E)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1433 := Oom.fuse_cancel _ _ _ _ _ _ q1432 q35 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1434 := Oom.fuse_both _ _ _ _ _ _ q1433 Oom.dotU (Int.ofNat 39) (Int.ofNat 0) (Int.ofNat 39) (@Eq.refl ℤ (Int.ofNat 39))
                                 have q1435 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 8) (Int.ofNat 3961)
                                 have q1436 := Oom.fuse_cancel _ _ _ _ _ _ q1435 q37 (Int.negSucc 7) (Int.ofNat 1) rfl
                                 have q1437 := Oom.fuse_both _ _ _ _ _ _ q1436 Oom.dotU (Int.ofNat 39) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q1438 := Oom.fuse_pos _ _ _ _ _ _ q1437 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q169
                                 have q1441 := fun (q1439 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (X E)) (Oom.dot (Int.negSucc 0) q37 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (higher E)
                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q37 _ _ _ rfl) q1439)
                                 have q1442 := Oom.fuse_both _ _ _ _ _ _ q43 q37 (Int.negSucc 6) (Int.negSucc 0) (Int.negSucc 7) rfl
                                 have q1443 := Oom.fuse_cancel _ _ _ _ _ _ q1442 (Oom.L (X E)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1444 := Oom.fuse_both _ _ _ _ _ _ q1443 Oom.dotU (Int.ofNat 39) (Int.ofNat 0) (Int.ofNat 39) rfl
                                 have q1445 := Oom.fuse_pos _ _ _ _ _ _ q1444 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1438 (Oom.FM.Forward.toHolds _ _ q1441)
                                 let q1447 := Oom.L (X E * q2)
                                 have q1450 := Oom.fuse_right _ _ _ _ _ _ q36 q37 (Int.negSucc 9) (Int.ofNat 10) rfl
                                 have q1451 := Oom.fuse_right _ _ _ _ _ _ q1450 (Oom.L (X E)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1452 := Oom.fuse_left _ _ _ _ _ _ q1451 q1447 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1453 := Oom.fuse_cancel _ _ _ _ _ _ q1452 q35 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1454 := Oom.fuse_both _ _ _ _ _ _ q1453 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q1455 := Oom.fuse_cancel _ _ _ _ _ _ q43 q37 (Int.ofNat 10) (Int.negSucc 9) rfl
                                 have q1456 := Oom.fuse_cancel _ _ _ _ _ _ q1455 (Oom.L (X E)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1457 := Oom.fuse_cancel _ _ _ _ _ _ q1456 q1447 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1458 := Oom.fuse_both _ _ _ _ _ _ q1457 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1463 := fun (q1459 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1447 (Oom.dot (Int.negSucc 0) (Oom.L q2) (Oom.dot (Int.negSucc 0) (Oom.L (X E)) Oom.dotZ)))))
                                   (q1460 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (X E)) Oom.dotZ))) (q1461 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L q2) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1447 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1459) q1460 q1461
                                 have q1464 := Oom.fuse_cancel _ _ _ _ _ _ q1450 (Oom.L (X E)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1465 := Oom.fuse_left _ _ _ _ _ _ q1464 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1466 := Oom.fuse_cancel _ _ _ _ _ _ q1465 q1447 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1467 := Oom.fuse_both _ _ _ _ _ _ q1466 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1468 := Oom.fuse_neg _ _ _ _ _ _ q1467 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q1455 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                                   (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powRow_lo _ _ q2 rfl 10 rfl (@Eq.refl Bool true))))
                                 have q1469 := Oom.fuse_right _ _ _ _ _ _ q43 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1470 := Oom.fuse_cancel _ _ _ _ _ _ q1469 (Oom.L (X E)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1471 := Oom.fuse_both _ _ _ _ _ _ q1470 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q1472 := Oom.fuse_pos _ _ _ _ _ _ q207 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q169
                                 have q1473 := Oom.fuse_pos _ _ _ _ _ _ q1471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1472 (Oom.FM.Forward.toHolds _ _ q1441)
                                 let q1474 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1447 (Oom.dot (Int.negSucc 0) (Oom.L (X E)) (Oom.dot (Int.negSucc 9) q37 Oom.dotZ)))
                                 have q1475 := Oom.FM.Forward.constImp (Oom.Miss false q1474) _ q1473
                                 have q1476 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 5001)
                                 have q1477 := Oom.fuse_cancel _ _ _ _ _ _ q1476 q37 (Int.negSucc 9) (Int.ofNat 1) rfl
                                 have q1478 := Oom.fuse_both _ _ _ _ _ _ q1477 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                 have q1479 := Oom.fuse_pos _ _ _ _ _ _ q1478 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q169
                                 have q1480 := Oom.fuse_right _ _ _ _ _ _ q43 q37 (Int.negSucc 9) (Int.negSucc 9) rfl
                                 have q1481 := Oom.fuse_cancel _ _ _ _ _ _ q1480 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1482 := Oom.fuse_both _ _ _ _ _ _ q1481 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q1483 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (@Eq.refl ℕ 10) (@Eq.refl Bool true)
                                 have q1484 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 9) q37 Oom.dotZ))) q1483
                                 have q1485 := Oom.fuse_pos _ _ _ _ _ _ q1482 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1479 q1484
                                 have q1486 := Oom.FM.Forward.constImp (Oom.Miss false q1474) _ q1485
                                 have q1487 := Oom.FM.Forward.lift3 _ _ _ _ q1463 q1468 q1475 q1486
                                 have q1488 := Oom.fuse_pos _ _ _ _ _ _ q1458 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1487)
                                 have q1489 := Oom.fuse_neg _ _ _ _ _ _ q1454 rfl rfl rfl true true q1488
                                 have q1493 := fun (q1 : Nat.lt (X E * q2) q33) => have q1449 := (fun (q1446 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q35 (Oom.dot (Int.negSucc 0) q1447 Oom.dotZ)))) => And.left
                                   (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1447 q35 _ _ rfl) q1446) :); have q1490 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1449 q1489) :);
                                   have q1491 := (Oom.fuse_pos _ _ _ _ _ _ q1434 rfl rfl rfl false _ q1445 q1490 :);
                                   (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q35 (Oom.dot (Int.ofNat 1) q39 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                      (Int.negSucc 0) q35 (Oom.dot (Int.ofNat 1) q1229 Oom.dotZ)))) _ q34 q1227 q1430 q1491 :)
                                 exact Nat.le_of_not_gt q1493)
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := Y E ^ 12
     let q3 := Y E ^ 10
     let q4 := Nat.clog 2 (X E * Y E ^ 5)
     let q5 := 1 + q4
     let q6 := shield 65536 * q5
     let q7 := X E * q3 + q6
     have q8 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q7))
     have q9 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
     let q10 := Oom.L (Y E)
     have q11 := Oom.fuse_right _ _ _ _ _ _ q9 q10 (Int.ofNat 10) (Int.negSucc 9) rfl
     let q12 := Oom.L (X E)
     have q13 := Oom.fuse_right _ _ _ _ _ _ q11 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
     let q14 := Oom.L (X E * q3)
     have q15 := Oom.fuse_left _ _ _ _ _ _ q13 q14 (Int.ofNat 1) (Int.ofNat 1) rfl
     let q16 := Oom.L q7
     have q17 := Oom.fuse_cancel _ _ _ _ _ _ q15 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) rfl
     have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
     have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q10 (Int.negSucc 9) (Int.ofNat 10) rfl
     have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q23 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     let q25 := Oom.L q3
     have q27 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (X E * q3))
     have q29 := fun (q24 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q14 (Oom.dot (Int.ofNat 1) q25 (Oom.dot (Int.ofNat 1) q12 Oom.dotZ))))) (q26 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q14 Oom.dotZ))) => And.left q27 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q14 _ _ _ (@Oom.Order.step _ _ q12 q25 _ _ rfl) rfl) q24) q26
     have q30 := Oom.fuse_cancel _ _ _ _ _ _ q11 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q31 := Oom.fuse_left _ _ _ _ _ _ q30 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 q14 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q34 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q3) _ (@Eq.refl ℕ 10) (@Eq.refl Bool true)
     have q35 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 5001)
     have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 q10 (Int.negSucc 9) (Int.ofNat 1) rfl
     have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
     have q40 := fun (q38 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 500)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (power E) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ _ q10 _ _ rfl) q38)
     have q41 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 500 :))
     have q42 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 499) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 500)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 500)))
     have q43 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.V (shield 500)) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
     have q45 := Oom.fuse_pos _ _ _ _ _ _ q44 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q42
     have q46 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.V (shield 500)) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 (Oom.L (2 ^ shield 500) :) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
     have q49 := Oom.fuse_neg _ _ _ _ _ _ q48 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q45
     have q50 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 500)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 500)) Oom.dotZ))) :) _ q41 q49
     have q51 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
     have q53 := Oom.fuse_pos _ _ _ _ _ _ q52 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q50)
     have q54 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
     have q57 := Oom.fuse_neg _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q53
     have q58 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q40 q57)
     have q59 := Oom.fuse_pos _ _ _ _ _ _ q37 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q58
     have q60 := Oom.fuse_cancel _ _ _ _ _ _ q11 q25 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q62 := Oom.fuse_neg _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q59
     have q63 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q25 (Oom.dot (Int.ofNat 10) q10 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
       (Int.negSucc 0) q25 Oom.dotZ))) _ q34 (@Oom.FM.Forward.trivialImp _) q62
     have q64 := Oom.fuse_cancel _ _ _ _ _ _ q20 q25 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q66 := Oom.fuse_pos _ _ _ _ _ _ q65 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q63)
     have q67 := Oom.fuse_neg _ _ _ _ _ _ q33 rfl rfl rfl false false q66
     have q68 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 11) (Int.ofNat 5501)
     have q69 := Oom.fuse_cancel _ _ _ _ _ _ q68 q10 (Int.negSucc 10) (Int.ofNat 1) rfl
     have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
     have q71 := Oom.fuse_pos _ _ _ _ _ _ q70 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q58
     have q74 := fun (q72 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.negSucc 0) q10 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (higher E) (@Oom.Order.restore _ _ _ _
       (@Oom.Order.step _ _ q10 q12 _ _ rfl) q72)
     have q75 := Oom.fuse_both _ _ _ _ _ _ q19 q10 (Int.negSucc 9) (Int.negSucc 0) (Int.negSucc 10) rfl
     have q76 := Oom.fuse_cancel _ _ _ _ _ _ q75 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q78 := Oom.fuse_pos _ _ _ _ _ _ q77 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q71 (Oom.FM.Forward.toHolds _ _ q74)
     have q79 := Oom.fuse_cancel _ _ _ _ _ _ q13 q14 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
     have q81 := Oom.fuse_neg _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q78
     have q82 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q29 q67 q81)
     have q83 := Oom.fuse_pos _ _ _ _ _ _ q23 rfl rfl rfl true _ Oom.miss_zero q82
     have q84 := Oom.fuse_neg _ _ _ _ _ _ q18 rfl rfl rfl false false q83
     have q85 := Oom.fuse_both _ _ _ _ _ _ q19 q10 (Int.negSucc 9) (Int.ofNat 1) (Int.negSucc 8) rfl
     have q86 := Oom.fuse_left _ _ _ _ _ _ q85 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
     let q87 := Oom.L q6
     have q88 := Oom.fuse_cancel _ _ _ _ _ _ q86 q87 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 0) (Int.ofNat 21) (Int.ofNat 21) (@Eq.refl ℤ (Int.ofNat 21))
     have q90 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 4979)
     have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 q10 (Int.negSucc 9) (Int.ofNat 1) rfl
     have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 21) (Int.negSucc 499) (Int.negSucc 0) rfl
     have q93 := Oom.fuse_pos _ _ _ _ _ _ q92 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q58
     have q94 := Oom.fuse_both _ _ _ _ _ _ q19 q10 (Int.negSucc 8) (Int.negSucc 0) (Int.negSucc 9) rfl
     have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 21) (Int.ofNat 0) (Int.ofNat 21) rfl
     have q97 := Oom.fuse_pos _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q93 (Oom.FM.Forward.toHolds _ _ q74)
     let q99 := Oom.L q5
     have q102 := fun (q98 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q87 (Oom.dot (Int.ofNat 1) q99 (Oom.dot (Int.ofNat 1) (Oom.L (shield 65536)) Oom.dotZ))))) (q100 : Oom.Miss false (Oom.dot
       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q87 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q6)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q87 _ _ _ (@Oom.Order.step _ _ _ q99 _ _ rfl) rfl) q98) q100
     have q103 := Oom.fuse_right _ _ _ _ _ _ q9 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q104 := Oom.fuse_left _ _ _ _ _ _ q103 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q105 := Oom.fuse_left _ _ _ _ _ _ q104 q99 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q106 := Oom.fuse_cancel _ _ _ _ _ _ q105 q87 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q107 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.ofNat 0) (Int.ofNat 21) (Int.negSucc 20) rfl
     have q108 := Oom.fuse_cancel _ _ _ _ _ _ q19 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q109 := Oom.fuse_left _ _ _ _ _ _ q108 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q110 := Oom.fuse_cancel _ _ _ _ _ _ q109 q99 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.negSucc 20) (Int.ofNat 5) (Int.negSucc 15) (@Eq.refl ℤ (Int.negSucc 15))
     have q112 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L (shield 65536)) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q113 := Oom.fuse_both _ _ _ _ _ _ q112 Oom.dotU (Int.negSucc 15) (Int.ofNat 16) (Int.ofNat 0) rfl
     have q114 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 65536)) Oom.dotZ)) (Oom.Laws.L_num_up _ _ (shield_eq 65536) 16 rfl)
     have q115 := Oom.fuse_pos _ _ _ _ _ _ q113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q114
     have q116 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
     have q117 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 504)
     have q118 := Oom.fuse_cancel _ _ _ _ _ _ q117 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.negSucc 3) (Int.negSucc 499) (Int.negSucc 0) rfl
     have q120 := Oom.fuse_pos _ _ _ _ _ _ q119 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q58
     have q121 := Oom.fuse_left _ _ _ _ _ _ q19 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q122 := Oom.fuse_cancel _ _ _ _ _ _ q121 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) rfl
     have q124 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
     have q125 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q124
     have q126 := Oom.fuse_pos _ _ _ _ _ _ q123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q120 q125
     have q127 := Oom.fuse_left _ _ _ _ _ _ q103 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q128 := Oom.fuse_cancel _ _ _ _ _ _ q127 q99 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
     have q130 := Oom.fuse_neg _ _ _ _ _ _ q129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q126
     let q131 := Nat.clog 2 (Y E ^ 5)
     have q132 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 (X E) + q131))
     have q133 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
     have q134 := Oom.fuse_cancel _ _ _ _ _ _ q133 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q135 := Oom.fuse_cancel _ _ _ _ _ _ q134 (Oom.L (Nat.clog 2 (X E))) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q136 := Oom.fuse_both _ _ _ _ _ _ q135 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q137 := Oom.fuse_pos _ _ _ _ _ _ q136 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_leRow _ _ (@logX E)))
     have q138 := Oom.fuse_left _ _ _ _ _ _ q103 (Oom.L (Nat.clog 2 (X E))) (Int.ofNat 1) (Int.ofNat 1) rfl
     let q139 := Oom.L (Nat.clog 2 (X E) + q131)
     have q140 := Oom.fuse_cancel _ _ _ _ _ _ q138 q139 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q142 := Oom.fuse_neg _ _ _ _ _ _ q141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q137
     let q144 := Oom.L (Nat.clog 2 (Y E) * 5)
     have q146 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 (Y E) * 5))
     have q148 := fun (q143 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q144 (Oom.dot (Int.ofNat 1) (Oom.L 5) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (Y E))) Oom.dotZ))))) (q145 : Oom.Miss false (Oom.dot
       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q144 Oom.dotZ))) => And.left q146 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q144 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q143) q145
     have q149 := Oom.fuse_left _ _ _ _ _ _ q103 (Oom.L (Nat.clog 2 (Y E))) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q150 := Oom.fuse_left _ _ _ _ _ _ q149 (Oom.L 5) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q151 := Oom.fuse_cancel _ _ _ _ _ _ q150 q144 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q153 := Oom.fuse_cancel _ _ _ _ _ _ q108 (Oom.L (Nat.clog 2 (Y E))) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q155 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (Y E))) (Oom.dot (Int.ofNat 1) q10 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (Oom.C.self (Y E)))
     have q156 := Oom.fuse_pos _ _ _ _ _ _ q154 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q155
     have q157 := Oom.fuse_left _ _ _ _ _ _ q121 (Oom.L (Nat.clog 2 (Y E))) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 (Oom.L 5) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q160 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 5) 3 (@Eq.refl Bool true)
     have q161 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 5) Oom.dotZ)) q160
     have q162 := Oom.fuse_pos _ _ _ _ _ _ q159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q156 q161
     have q163 := Oom.fuse_neg _ _ _ _ _ _ q152 rfl rfl rfl false false q162
     have q164 := Oom.FM.Forward.lift2 _ _ _ q148 q163 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q103 q144 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 3))) (@Eq.refl Bool true)
       (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q120)
     have q165 := Oom.fuse_cancel _ _ _ _ _ _ q108 q144 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q166 := Oom.fuse_both _ _ _ _ _ _ q165 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
     have q167 := Oom.fuse_pos _ _ _ _ _ _ q166 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q164)
     have q168 := Oom.fuse_left _ _ _ _ _ _ q103 q144 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q169 := Oom.fuse_cancel _ _ _ _ _ _ q168 (Oom.L q131) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q171 := Oom.fuse_neg _ _ _ _ _ _ q170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q167
     have q172 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q131) (Oom.dot (Int.ofNat 1) q144 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.C.pow (Y E) 5)) q171
     have q173 := Oom.fuse_cancel _ _ _ _ _ _ q108 (Oom.L q131) (Int.ofNat 1) (Int.negSucc 0) rfl
     have q174 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q175 := Oom.fuse_pos _ _ _ _ _ _ q174 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q172)
     have q176 := Oom.fuse_left _ _ _ _ _ _ q103 (Oom.L q131) (Int.ofNat 1) (Int.ofNat 1) rfl
     have q177 := Oom.fuse_cancel _ _ _ _ _ _ q176 q139 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
     have q179 := Oom.fuse_neg _ _ _ _ _ _ q178 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q175
     have q180 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q139 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (X E))) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
       (Int.negSucc 0) q139 (Oom.dot (Int.ofNat 1) (Oom.L q131) Oom.dotZ)))) _ (And.left q132) q142 q179
     have q181 := Oom.fuse_cancel _ _ _ _ _ _ q108 q139 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
     have q183 := Oom.fuse_pos _ _ _ _ _ _ q182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q180)
     have q184 := Oom.fuse_left _ _ _ _ _ _ q103 q139 (Int.ofNat 1) (Int.ofNat 1) rfl
     let q185 := Oom.L q4
     have q186 := Oom.fuse_cancel _ _ _ _ _ _ q184 q185 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
     have q188 := Oom.fuse_neg _ _ _ _ _ _ q187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q183
     have q189 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q185 (Oom.dot (Int.ofNat 1) q139 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q4 _ (@Oom.C.mul _ _)) q188
     have q190 := Oom.fuse_cancel _ _ _ _ _ _ q108 q185 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
     have q192 := Oom.fuse_pos _ _ _ _ _ _ q191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q189)
     have q193 := Oom.fuse_left _ _ _ _ _ _ q103 q185 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 q99 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
     have q196 := Oom.fuse_neg _ _ _ _ _ _ q195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q192
     have q197 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q99 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q99
       (Oom.dot (Int.ofNat 1) q185 Oom.dotZ)))) _ q116 q130 q196
     have q198 := Oom.fuse_pos _ _ _ _ _ _ q111 rfl rfl rfl true _ q115 (Oom.FM.Forward.toHolds _ _ q197)
     have q199 := Oom.fuse_neg _ _ _ _ _ _ q107 rfl rfl rfl false false q198
     have q200 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 522)
     have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.negSucc 21) (Int.negSucc 499) (Int.negSucc 0) rfl
     have q203 := Oom.fuse_pos _ _ _ _ _ _ q202 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q58
     have q204 := Oom.fuse_cancel _ _ _ _ _ _ q103 q87 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.negSucc 0) (Int.ofNat 21) (Int.negSucc 21) rfl
     have q206 := Oom.fuse_neg _ _ _ _ _ _ q205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q203
     have q207 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q102 q199 q206)
     have q208 := Oom.fuse_pos _ _ _ _ _ _ q89 rfl rfl rfl true _ q97 q207
     have q209 := Oom.fuse_left _ _ _ _ _ _ q13 q87 (Int.ofNat 1) (Int.ofNat 1) rfl
     have q210 := Oom.fuse_cancel _ _ _ _ _ _ q209 q16 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q211 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q212 := Oom.fuse_neg _ _ _ _ _ _ q211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q208
     have q213 := Oom.fuse_both _ _ _ _ _ _ q19 q10 (Int.ofNat 10) (Int.negSucc 11) (Int.negSucc 1) rfl
     have q214 := Oom.fuse_cancel _ _ _ _ _ _ q213 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q215 := Oom.fuse_cancel _ _ _ _ _ _ q214 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
     have q217 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 999)
     have q218 := Oom.fuse_cancel _ _ _ _ _ _ q217 q10 (Int.negSucc 1) (Int.ofNat 1) rfl
     have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.ofNat 1) (Int.negSucc 499) (Int.negSucc 0) rfl
     have q220 := Oom.fuse_pos _ _ _ _ _ _ q219 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q58
     let q222 := Oom.L (X E * q2)
     have q225 := Oom.fuse_right _ _ _ _ _ _ q9 q10 (Int.negSucc 11) (Int.ofNat 12) rfl
     have q226 := Oom.fuse_right _ _ _ _ _ _ q225 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q227 := Oom.fuse_left _ _ _ _ _ _ q226 q222 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q228 := Oom.fuse_cancel _ _ _ _ _ _ q227 q16 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
     have q230 := Oom.fuse_cancel _ _ _ _ _ _ q19 q10 (Int.ofNat 12) (Int.negSucc 11) rfl
     have q231 := Oom.fuse_cancel _ _ _ _ _ _ q230 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
     have q232 := Oom.fuse_cancel _ _ _ _ _ _ q231 q222 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q238 := fun (q234 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q222 (Oom.dot (Int.negSucc 0) (Oom.L q2) (Oom.dot (Int.negSucc 0) q12 Oom.dotZ))))) (q235 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
       (Oom.dot (Int.negSucc 0) q12 Oom.dotZ))) (q236 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
       (@Oom.Order.ins _ q222 _ _ _ (@Oom.Order.step _ _ q12 _ _ _ rfl) rfl) q234) q235 q236
     have q239 := Oom.fuse_cancel _ _ _ _ _ _ q225 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q240 := Oom.fuse_left _ _ _ _ _ _ q239 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
     have q241 := Oom.fuse_cancel _ _ _ _ _ _ q240 q222 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
     have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
     have q243 := Oom.fuse_neg _ _ _ _ _ _ q242 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q230 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powRow_lo _ _ q2 rfl 12 rfl (@Eq.refl Bool true))))
     have q244 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 501)
     have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
     have q247 := Oom.fuse_pos _ _ _ _ _ _ q246 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q58
     have q248 := Oom.fuse_right _ _ _ _ _ _ q19 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
     have q249 := Oom.fuse_cancel _ _ _ _ _ _ q248 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
     have q250 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q251 := Oom.fuse_pos _ _ _ _ _ _ q250 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q247 (Oom.FM.Forward.toHolds _ _ q74)
     let q252 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q222 (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.negSucc 11) q10 Oom.dotZ)))
     have q253 := Oom.FM.Forward.constImp (Oom.Miss false q252) _ q251
     have q254 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 12) (Int.ofNat 6001)
     have q255 := Oom.fuse_cancel _ _ _ _ _ _ q254 q10 (Int.negSucc 11) (Int.ofNat 1) rfl
     have q256 := Oom.fuse_both _ _ _ _ _ _ q255 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
     have q257 := Oom.fuse_pos _ _ _ _ _ _ q256 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q58
     have q258 := Oom.fuse_right _ _ _ _ _ _ q19 q10 (Int.negSucc 11) (Int.negSucc 11) rfl
     have q259 := Oom.fuse_cancel _ _ _ _ _ _ q258 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
     have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
     have q261 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (@Eq.refl ℕ 12) (@Eq.refl Bool true)
     have q262 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 11) q10 Oom.dotZ))) q261
     have q263 := Oom.fuse_pos _ _ _ _ _ _ q260 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q257 q262
     have q264 := Oom.FM.Forward.constImp (Oom.Miss false q252) _ q263
     have q265 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q238 q243 q253 q264)
     have q266 := Oom.fuse_pos _ _ _ _ _ _ q233 rfl rfl rfl true _ Oom.miss_zero q265
     have q267 := Oom.fuse_neg _ _ _ _ _ _ q229 rfl rfl rfl true true q266
     have q271 := fun (q1 : Nat.lt (X E * q2) q7) => have q224 := (fun (q221 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot (Int.negSucc 0) q222 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q222 q16 _ _ rfl) q221) :); have q268 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q224 q267) :);
       have q269 := (Oom.fuse_pos _ _ _ _ _ _ q216 rfl rfl rfl false _ q220 q268 :); (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q16 (Oom.dot (Int.ofNat 1) q14 Oom.dotZ)))) (Oom.Miss false
                                                                                        (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q16 (Oom.dot (Int.ofNat 1) q87 Oom.dotZ)))) _ q8 q84 q212 q269 :)
     exact Nat.le_of_not_gt q271)

lemma valid_wire : Gates E.valid (E.X * E.Y ^ 40) := by
  refine Gates.congr (f := fun k =>
    (∀ a, E.head a ≤ (k.width a).val) ∧
    ∑ a, (k.width a).val ≤ E.N * E.r.mass ∧
    marked E.M k ≤ E.r.mark ∧
    E.accept (E.amount k)) ?_ ?_
  · unfold marked
    (suffices q0 : (tally fun (i : E.M.A) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + (OfNat.ofNat (nat_lit 16) * max (span fun (s : Key E.M.A E.w E.b) => head E i) (span fun
       (s : Key E.M.A E.w E.b) => (s.width i).val) + OfNat.ofNat (nat_lit 1))) + Nat.card E.M.A + (∑ i : E.M.A, (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + Finset.card
       (α := E.M.A) Finset.univ * (OfNat.ofNat (nat_lit 16) * span fun (s : Key E.M.A E.w E.b) => ∑ a : E.M.A, (s.width a).val) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 16) * max (span fun (s : Key E.M.A E.w E.b) =>
       ∑ a : E.M.A, (s.width a).val) (span fun (s : Key E.M.A E.w E.b) => E.N * Request.mass E.r) + OfNat.ofNat (nat_lit 1)) + ((∑ i : E.M.A, if E.M.cost i = OfNat.ofNat (nat_lit 0) then OfNat.ofNat (nat_lit 0) + OfNat.ofNat
       (nat_lit 0) + OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)) + Finset.card (α := E.M.A) Finset.univ * (OfNat.ofNat (nat_lit 16) * span fun (s : Key E.M.A E.w E.b) => ∑ a : E.M.A, if E.M.cost a = OfNat.ofNat (nat_lit 0) then
       (s.width a).val else OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 16) * max (span fun (s : Key E.M.A E.w E.b) => ∑ a : E.M.A, if E.M.cost a = OfNat.ofNat (nat_lit 0) then (s.width a).val else OfNat.ofNat
       (nat_lit 0)) (span fun (s : Key E.M.A E.w E.b) => E.r.mark) + OfNat.ofNat (nat_lit 1)) + (OfNat.ofNat (nat_lit 0) + X E * Y E ^ OfNat.ofNat (nat_lit 12) + X E * Y E ^ OfNat.ofNat (nat_lit 12)) + OfNat.ofNat (nat_lit 1)) + OfNat.ofNat
       (nat_lit 1)) + OfNat.ofNat (nat_lit 1) ≤ X E * Y E ^ OfNat.ofNat (nat_lit 40) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q1 := E.M
        have q3 := @Key.bus_finite _ (@Finite.of_fintype q1.A q1.finA) E.w E.b
        have q4 := @Cost.map _ _ _ _ _ _ _ _ (fun s => s) _ (@Cost.own _ _) (Key.bus_proj_width q1.A E.w E.b)
        have q7 := fun (q2 : q1.A) => have q5 := (Cost.map (Cost.eval q4 q2) (@Gates.fin_val (E.w + 1)) :); have q6 := (@Cost.const (Key q1.A E.w E.b) ℕ instBusNat (Deck.own (Key q1.A E.w E.b)) (head E q2) :);
          (@Cost.leNat _ _ _ _ _ _ q3 q6 q5 :)
        have q8 := @Cost.lam _ _ _ (@Finite.of_fintype q1.A q1.finA) _ _ _ _ q7
        have q9 := @Gates.allFin _ (@Finite.of_fintype q1.A q1.finA)
        have q12 := fun (q10 : q1.A) => Cost.map (@Cost.eval _ _ _ _ _ _ _ q4 q10) (@Gates.fin_val (E.w + 1))
        have q13 := @Cost.const (Key q1.A E.w E.b) ℕ instBusNat (Deck.own (Key q1.A E.w E.b)) (E.N * Request.mass E.r)
        have q14 := @Cost.leNat _ _ _ _ _ _ q3 (@Cost.sumNat _ _ _ q3 _ _ Finset.univ q12) q13
        have q17 := @Cost.const (Key q1.A E.w E.b) ℕ instBusNat (Deck.own (Key q1.A E.w E.b)) 0
        have q19 := fun (q15 : q1.A) => have q16 := (Cost.map (@Cost.eval _ _ _ _ _ _ _ q4 q15) (@Gates.fin_val (E.w + 1)) :); (@Cost.static _ _ _ _ _ _ _ _ (q1.cost q15 = 0) (instDecidableEqRat (q1.cost q15) 0) q16 q17 :)
        have q20 := @Cost.const (Key q1.A E.w E.b) ℕ instBusNat (Deck.own (Key q1.A E.w E.b)) E.r.mark
        have q21 := @Cost.leNat _ _ _ _ _ _ q3 (@Cost.sumNat _ _ _ q3 _ _ Finset.univ q19) q20
        have q22 := @Cost.map _ _ _ _ _ _ _ _ (fun s => s) _ (@Cost.own _ _) (amount_wire E)
        have q23 := Cost.map (Cost.pair q21 (Cost.map q22 (accept_wire E))) Gates.andProp
        have q24 := Cost.pair (Cost.map q8 q9) (Cost.map (Cost.pair q14 q23) Gates.andProp)
        exact Cost.le (Cost.map q24 Gates.andProp) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := Y E ^ 40
                                                          let q3 := E.M
                                                          have q4 := @Finite.of_fintype q3.A q3.finA
                                                          let q5 := E.w + 1
                                                          let q6 := tally fun (i : q3.A) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + (OfNat.ofNat (nat_lit 16) * max (span fun
                                                            (s : Key q3.A E.w E.b) => head E i) (span fun (s : Key q3.A E.w E.b) => (s.width i).val) + OfNat.ofNat (nat_lit 1))
                                                          let q7 := Nat.card q3.A
                                                          let q8 := q6 + q7
                                                          let q9 := ∑ i : q3.A, (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))
                                                          let q10 := Finset.card (α := q3.A) Finset.univ
                                                          let q11 := span fun (s : Key q3.A E.w E.b) => ∑ a : q3.A, (s.width a).val
                                                          let q12 := 16 * q11
                                                          let q13 := q10 * q12
                                                          let q14 := q9 + q13
                                                          let q15 := q14 + 0
                                                          let q16 := E.N
                                                          let q17 := span fun (s : Key q3.A E.w E.b) => q16 * Request.mass E.r
                                                          let q18 := max q11 q17
                                                          let q19 := 16 * q18
                                                          let q20 := q19 + 1
                                                          let q21 := q15 + q20
                                                          let q22 := ∑ i, if q3.cost i = 0 then 0 + 0 + 0 else 0
                                                          let q23 := span fun (s : Key q3.A E.w E.b) => ∑ a : q3.A, if q3.cost a = OfNat.ofNat (nat_lit 0) then (s.width a).val else OfNat.ofNat (nat_lit 0)
                                                          let q24 := 16 * q23
                                                          let q25 := q10 * q24
                                                          let q26 := q22 + q25
                                                          let q27 := q26 + 0
                                                          let q28 := max q23 (span fun (s : Key q3.A E.w E.b) => E.r.mark)
                                                          let q29 := 16 * q28
                                                          let q30 := q29 + 1
                                                          let q31 := q27 + q30
                                                          let q32 := X E * Y E ^ 12
                                                          let q33 := 0 + q32
                                                          let q34 := q33 + q32
                                                          let q35 := q31 + q34
                                                          let q36 := q35 + 1
                                                          let q37 := q21 + q36
                                                          let q38 := q37 + 1
                                                          let q39 := q8 + q38
                                                          let q40 := q39 + 1
                                                          have q41 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q40))
                                                          have q42 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                          let q43 := Oom.L (Y E)
                                                          have q44 := Oom.fuse_right _ _ _ _ _ _ q42 q43 (Int.ofNat 12) (Int.negSucc 11) rfl
                                                          let q45 := Oom.L (X E)
                                                          have q46 := Oom.fuse_right _ _ _ _ _ _ q44 q45 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          let q47 := Oom.L q39
                                                          have q48 := Oom.fuse_left _ _ _ _ _ _ q46 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q49 := Oom.L q40
                                                          have q50 := Oom.fuse_cancel _ _ _ _ _ _ q48 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.negSucc 5) rfl
                                                          have q52 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                          have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 q43 (Int.negSucc 11) (Int.ofNat 12) rfl
                                                          have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 q45 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 q47 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                                                          have q57 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q39))
                                                          have q58 := Oom.fuse_both _ _ _ _ _ _ q52 q43 (Int.negSucc 11) (Int.ofNat 2) (Int.negSucc 9) rfl
                                                          have q59 := Oom.fuse_left _ _ _ _ _ _ q58 q45 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          let q60 := Oom.L q8
                                                          have q61 := Oom.fuse_cancel _ _ _ _ _ _ q59 q60 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.negSucc 4) (Int.ofNat 8) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                          have q63 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 11) (Int.ofNat 5497)
                                                          have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 q43 (Int.negSucc 10) (Int.ofNat 1) rfl
                                                          have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 3) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                          have q68 := fun (q66 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q43 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 500)) Oom.dotZ))) :)) =>
                                                            Oom.Laws.L_leRow _ _ (power E) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q43 _ _ rfl) q66)
                                                          have q69 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 500 :))
                                                          have q70 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 499) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 500)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 500)))
                                                          have q71 := Oom.fuse_cancel _ _ _ _ _ _ q52 (Oom.V (shield 500)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
                                                          have q73 := Oom.fuse_pos _ _ _ _ _ _ q72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q70
                                                          have q74 := Oom.fuse_left _ _ _ _ _ _ q42 (Oom.V (shield 500)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 (Oom.L (2 ^ shield 500) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
                                                          have q77 := Oom.fuse_neg _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q73
                                                          have q78 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 500)) (Oom.dot (Int.negSucc 0) (Oom.V
                                                            (shield 500)) Oom.dotZ))) :) _ q69 q77
                                                          have q79 := Oom.fuse_cancel _ _ _ _ _ _ q52 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 500) (Int.negSucc 499) (Int.ofNat 0) rfl
                                                          have q81 := Oom.fuse_pos _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q78)
                                                          have q82 := Oom.fuse_left _ _ _ _ _ _ q42 (Oom.L (2 ^ shield 500) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
                                                          have q85 := Oom.fuse_neg _ _ _ _ _ _ q84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q81
                                                          have q86 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q68 q85)
                                                          have q87 := Oom.fuse_pos _ _ _ _ _ _ q65 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q86
                                                          have q90 := fun (q88 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q45 (Oom.dot (Int.negSucc 0) q43 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (higher E)
                                                            (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q43 q45 _ _ rfl) q88)
                                                          have q91 := Oom.fuse_both _ _ _ _ _ _ q52 q43 (Int.negSucc 9) (Int.negSucc 0) (Int.negSucc 10) rfl
                                                          have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 q45 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
                                                          have q94 := Oom.fuse_pos _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q87 (Oom.FM.Forward.toHolds _ _ q90)
                                                          have q95 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
                                                          have q96 := Oom.fuse_right _ _ _ _ _ _ q42 q43 (Int.ofNat 2) (Int.negSucc 1) rfl
                                                          let q97 := Oom.L q6
                                                          have q98 := Oom.fuse_left _ _ _ _ _ _ q96 q97 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 q60 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 1) (Int.ofNat 8) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          let q102 := peak fun (i : q3.A) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + (OfNat.ofNat (nat_lit 16) * max (span fun
                                                            (s : Key q3.A E.w E.b) => head E i) (span fun (s : Key q3.A E.w E.b) => (s.width i).val) + OfNat.ofNat (nat_lit 1))
                                                          let q103 := Oom.L (q7 * q102)
                                                          let q104 := Oom.L q102
                                                          let q105 := Oom.dot (Int.ofNat 1) (Oom.L q7) Oom.dotZ
                                                          have q108 := fun (q101 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q103 (Oom.dot (Int.ofNat 1) q104 q105)))) (q106 : Oom.Miss false (Oom.dot
                                                            (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q103 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q7 q102 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q103 _ _ _
                                                            (@Oom.Order.step _ _ _ q104 _ q105 rfl) rfl) q101) q106
                                                          have q109 := Oom.fuse_left _ _ _ _ _ _ q96 (Oom.L q7) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q110 := Oom.fuse_left _ _ _ _ _ _ q109 q104 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q111 := Oom.fuse_cancel _ _ _ _ _ _ q110 q103 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q112 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q113 := Oom.fuse_both _ _ _ _ _ _ q52 q43 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q114 := Oom.fuse_left _ _ _ _ _ _ q113 (Oom.L q7) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 q104 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q117 := Oom.fuse_right _ _ _ _ _ _ q42 q43 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q118 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L (Job.base E.toJob)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q119 := Oom.fuse_cancel _ _ _ _ _ _ q118 (Oom.L q7) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q121 := Oom.fuse_cancel _ _ _ _ _ _ q52 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q122 := Oom.fuse_cancel _ _ _ _ _ _ q121 (Oom.L (Job.base E.toJob)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q124 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Job.base E.toJob)) (Oom.dot (Int.ofNat 1) q43 Oom.dotZ))) (Oom.Laws.L_leRow _ _
                                                            (cover E))
                                                          have q125 := Oom.fuse_pos _ _ _ _ _ _ q123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q124
                                                          have q126 := Oom.fuse_neg _ _ _ _ _ _ q120 rfl rfl rfl false false q125
                                                          have q127 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q7) (Oom.dot (Int.ofNat 1) (Oom.L (Job.base E.toJob)) Oom.dotZ)))) _
                                                            (Oom.Laws.L_leRow _ _ (baseA E)) q126
                                                          have q128 := Oom.fuse_cancel _ _ _ _ _ _ q121 (Oom.L q7) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q130 := Oom.fuse_pos _ _ _ _ _ _ q129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q127)
                                                          have q146 := fun (q131 : q3.A) => have q133 := (fun (q132 : Key q3.A E.w E.b) => Nat.le_trans (head_le E q131) (Nat.le_refl E.w) :); have q134 := (Oom.Push.add _ _ _ _ (peak_le q133)
                                                            (Nat.le_refl 1) :); have q135 := (@Eq.refl ℕ (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : Key q3.A E.w E.b) => head E q131) + OfNat.ofNat (nat_lit 1))) :);
                                                            have q136 := (Oom.eq_le (span fun (s : Key q3.A E.w E.b) => head E q131) _ q135 :); have q139 := (fun (q137 : Key q3.A E.w E.b) => Nat.le_trans (Nat.le_of_lt (@Oom.fin_lt q5
                                                            (q137.width q131))) (Nat.le_refl q5) :); have q140 := (Oom.Push.add _ _ _ _ (peak_le q139) (Nat.le_refl 1) :); have q141 := (@Eq.refl ℕ (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak
                                                            fun (s : Key q3.A E.w E.b) => (s.width q131).val) + OfNat.ofNat (nat_lit 1))) :); have q142 := (Oom.eq_le (span fun (s : Key q3.A E.w E.b) => (s.width q131).val) _ q141 :);
                                                            have q143 := (Oom.Push.maxi _ _ _ _ (Nat.le_trans q136 (Oom.Push.cLog _ _ q134)) (Nat.le_trans q142 (Oom.Push.cLog _ _ q140)) :); have q144 := (Oom.Push.add _ _ _ _
                                                            (Oom.Push.mul _ _ _ _ (Nat.le_refl 16) q143) (Nat.le_refl 1) :); (Oom.Push.add _ _ _ _ (Nat.le_refl (0 + (0 + 0 + 0))) q144 :)
                                                          let q147 := Nat.clog 2 q5
                                                          let q148 := Nat.clog 2 (q5 + 1)
                                                          let q149 := max q147 q148
                                                          let q150 := 16 * q149
                                                          let q151 := q150 + 1
                                                          have q152 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + (0 + 0 + 0) + q151))
                                                          have q153 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q151))
                                                          let q155 := Oom.L q150
                                                          let q156 := Oom.L q149
                                                          have q159 := fun (q154 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q155 (Oom.dot (Int.ofNat 1) q156 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))))
                                                            (q157 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q155 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q150))
                                                            (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q155 _ _ _ (@Oom.Order.step _ _ _ q156 _ _ rfl) rfl) q154) q157
                                                          have q160 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q161 := Oom.fuse_left _ _ _ _ _ _ q160 q156 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q162 := Oom.fuse_cancel _ _ _ _ _ _ q161 q155 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                                          let q164 := max (Nat.clog 2 E.w) (Nat.clog 2 1)
                                                          have q165 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q164 + 1)))
                                                          have q166 := Oom.fuse_cancel _ _ _ _ _ _ q121 (Oom.L (Nat.clog 2 (X E))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q168 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (X E))) (Oom.dot (Int.ofNat 1) q43 Oom.dotZ))) (Oom.Laws.L_leRow _ _
                                                            (logX E))
                                                          have q169 := Oom.fuse_pos _ _ _ _ _ _ q167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q168
                                                          have q170 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L (Nat.clog 2 (X E))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q171 := Oom.fuse_cancel _ _ _ _ _ _ q170 (Oom.L (Nat.clog 2 E.w)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q173 := Oom.fuse_neg _ _ _ _ _ _ q172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q169
                                                          have q174 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 E.w)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2
                                                            (X E))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (hw E))) q173
                                                          have q175 := Oom.fuse_cancel _ _ _ _ _ _ q121 (Oom.L (Nat.clog 2 E.w)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q176 := Oom.fuse_both _ _ _ _ _ _ q175 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q177 := Oom.fuse_pos _ _ _ _ _ _ q176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q174)
                                                          have q178 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L (Nat.clog 2 E.w)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q179 := Oom.L q164
                                                          have q180 := Oom.fuse_cancel _ _ _ _ _ _ q178 q179 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q181 := Oom.fuse_both _ _ _ _ _ _ q180 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q182 := Oom.fuse_neg _ _ _ _ _ _ q181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q177
                                                          have q183 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 501)
                                                          have q184 := Oom.fuse_cancel _ _ _ _ _ _ q183 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q185 := Oom.fuse_both _ _ _ _ _ _ q184 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                          have q186 := Oom.fuse_pos _ _ _ _ _ _ q185 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q86
                                                          have q187 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                          have q188 := Oom.fuse_left _ _ _ _ _ _ q42 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q189 := Oom.fuse_cancel _ _ _ _ _ _ q188 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q190 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q191 := Oom.fuse_cancel _ _ _ _ _ _ q52 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q192 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                          have q193 := Oom.fuse_pos _ _ _ _ _ _ q192 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                          have q194 := Oom.fuse_neg _ _ _ _ _ _ q190 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q193
                                                          have q195 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _
                                                            (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q187)) q194
                                                          have q196 := Oom.fuse_left _ _ _ _ _ _ q52 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q199 := Oom.fuse_pos _ _ _ _ _ _ q198 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q186 (Oom.FM.Forward.toHolds _ _ q195)
                                                          have q200 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 q179 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q203 := Oom.fuse_neg _ _ _ _ _ _ q202 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q199
                                                          let q204 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 E.w)) Oom.dotZ
                                                          have q205 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q179 q204))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                            (Int.negSucc 0) q179 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q164)) q182 q203
                                                          have q206 := Oom.fuse_cancel _ _ _ _ _ _ q121 q179 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q207 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q208 := Oom.fuse_pos _ _ _ _ _ _ q207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q205)
                                                          have q209 := Oom.fuse_left _ _ _ _ _ _ q117 q179 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q210 := Oom.L (q164 + 1)
                                                          have q211 := Oom.fuse_cancel _ _ _ _ _ _ q209 q210 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q213 := Oom.fuse_neg _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q208
                                                          have q214 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 500)
                                                          have q215 := Oom.fuse_cancel _ _ _ _ _ _ q214 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.ofNat 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                          have q217 := Oom.fuse_pos _ _ _ _ _ _ q216 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q86
                                                          have q218 := Oom.fuse_cancel _ _ _ _ _ _ q196 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q220 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                                          have q221 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q220
                                                          have q222 := Oom.fuse_pos _ _ _ _ _ _ q219 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q217 q221
                                                          have q223 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q224 := Oom.fuse_cancel _ _ _ _ _ _ q223 q210 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q226 := Oom.fuse_neg _ _ _ _ _ _ q225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q222
                                                          have q227 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q210 (Oom.dot (Int.ofNat 1) q179 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q210 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q165 q213 q226
                                                          have q228 := Oom.fuse_cancel _ _ _ _ _ _ q121 q210 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q230 := Oom.fuse_pos _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q227)
                                                          have q231 := Oom.fuse_left _ _ _ _ _ _ q117 q210 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q232 := Oom.fuse_cancel _ _ _ _ _ _ q231 (Oom.L q147) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q234 := Oom.fuse_neg _ _ _ _ _ _ q233 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q230
                                                          have q235 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q147) (Oom.dot (Int.ofNat 1) q210 Oom.dotZ)))) _
                                                            (@Oom.Laws.L_leRow q147 _ (@Oom.C.add _ _)) q234
                                                          have q236 := Oom.fuse_cancel _ _ _ _ _ _ q121 (Oom.L q147) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q238 := Oom.fuse_pos _ _ _ _ _ _ q237 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl)
                                                            (Oom.FM.Forward.toHolds _ _ q235)
                                                          have q239 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L q147) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q240 := Oom.fuse_cancel _ _ _ _ _ _ q239 q156 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q241 := Oom.fuse_both _ _ _ _ _ _ q240 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q242 := Oom.fuse_neg _ _ _ _ _ _ q241 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q238
                                                          let q243 := max q147 (Nat.clog 2 1)
                                                          have q244 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q243 + 1)))
                                                          have q245 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 502)
                                                          have q246 := Oom.fuse_cancel _ _ _ _ _ _ q245 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q247 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.negSucc 1) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                          have q248 := Oom.fuse_pos _ _ _ _ _ _ q247 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q86
                                                          have q249 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
                                                          have q250 := Oom.fuse_pos _ _ _ _ _ _ q249 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q248 (Oom.FM.Forward.toHolds _ _ q195)
                                                          let q251 := Oom.L q243
                                                          have q252 := Oom.fuse_cancel _ _ _ _ _ _ q200 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q253 := Oom.fuse_both _ _ _ _ _ _ q252 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q254 := Oom.fuse_neg _ _ _ _ _ _ q253 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q250
                                                          let q255 := Oom.dot (Int.ofNat 1) (Oom.L q147) Oom.dotZ
                                                          have q256 := Oom.fuse_cancel _ _ _ _ _ _ q239 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q258 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q259 := Oom.fuse_pos _ _ _ _ _ _ q258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q235)
                                                          have q260 := Oom.fuse_neg _ _ _ _ _ _ q257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q259
                                                          have q261 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q251 q255))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                            (Int.negSucc 0) q251 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q243)) q260 q254
                                                          have q262 := Oom.fuse_cancel _ _ _ _ _ _ q121 q251 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q264 := Oom.fuse_pos _ _ _ _ _ _ q263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q261)
                                                          have q265 := Oom.fuse_left _ _ _ _ _ _ q117 q251 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q266 := Oom.L (q243 + 1)
                                                          have q267 := Oom.fuse_cancel _ _ _ _ _ _ q265 q266 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q268 := Oom.fuse_both _ _ _ _ _ _ q267 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q269 := Oom.fuse_neg _ _ _ _ _ _ q268 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q264
                                                          have q270 := Oom.fuse_cancel _ _ _ _ _ _ q223 q266 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q272 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q273 := Oom.fuse_pos _ _ _ _ _ _ q272 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q186 q221
                                                          have q274 := Oom.fuse_neg _ _ _ _ _ _ q271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q273
                                                          have q275 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q266 (Oom.dot (Int.ofNat 1) q251 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q266 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q244 q269 q274
                                                          have q276 := Oom.fuse_cancel _ _ _ _ _ _ q121 q266 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q277 := Oom.fuse_both _ _ _ _ _ _ q276 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q278 := Oom.fuse_pos _ _ _ _ _ _ q277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q275)
                                                          have q279 := Oom.fuse_left _ _ _ _ _ _ q117 q266 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q280 := Oom.L q148
                                                          have q281 := Oom.fuse_cancel _ _ _ _ _ _ q279 q280 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q283 := Oom.fuse_neg _ _ _ _ _ _ q282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q278
                                                          have q284 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q280 (Oom.dot (Int.ofNat 1) q266 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q148 _
                                                            (@Oom.C.add q5 _)) q283
                                                          have q285 := Oom.fuse_cancel _ _ _ _ _ _ q121 q280 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q286 := Oom.fuse_both _ _ _ _ _ _ q285 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q287 := Oom.fuse_pos _ _ _ _ _ _ q286 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q284)
                                                          have q288 := Oom.fuse_left _ _ _ _ _ _ q117 q280 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q289 := Oom.fuse_cancel _ _ _ _ _ _ q288 q156 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q290 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q291 := Oom.fuse_neg _ _ _ _ _ _ q290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q287
                                                          have q292 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q156 q255))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                            (Int.negSucc 0) q156 (Oom.dot (Int.ofNat 1) q280 Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q149)) q242 q291
                                                          have q293 := Oom.fuse_left _ _ _ _ _ _ q121 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q294 := Oom.fuse_cancel _ _ _ _ _ _ q293 q156 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q295 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.negSucc 5) (Int.ofNat 2) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                          have q296 := Oom.fuse_cancel _ _ _ _ _ _ q52 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                                                          have q298 := Oom.fuse_pos _ _ _ _ _ _ q297 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 16 rfl 4 (@Eq.refl Bool true)))
                                                          have q299 := Oom.fuse_pos _ _ _ _ _ _ q295 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q298 (Oom.FM.Forward.toHolds _ _ q292)
                                                          have q300 := Oom.fuse_neg _ _ _ _ _ _ q163 rfl rfl rfl false false q299
                                                          have q301 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 507)
                                                          have q302 := Oom.fuse_cancel _ _ _ _ _ _ q301 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q303 := Oom.fuse_both _ _ _ _ _ _ q302 Oom.dotU (Int.negSucc 6) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                          have q304 := Oom.fuse_pos _ _ _ _ _ _ q303 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q86
                                                          have q305 := Oom.fuse_cancel _ _ _ _ _ _ q117 q155 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q306 := Oom.fuse_both _ _ _ _ _ _ q305 Oom.dotU (Int.negSucc 0) (Int.ofNat 6) (Int.negSucc 6) rfl
                                                          have q307 := Oom.fuse_neg _ _ _ _ _ _ q306 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q304
                                                          have q308 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q159 q300 q307)
                                                          have q309 := Oom.fuse_cancel _ _ _ _ _ _ q121 q155 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q310 := Oom.fuse_both _ _ _ _ _ _ q309 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) rfl
                                                          have q311 := Oom.fuse_pos _ _ _ _ _ _ q310 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q308
                                                          have q312 := Oom.fuse_left _ _ _ _ _ _ q117 q155 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q313 := Oom.L q151
                                                          have q314 := Oom.fuse_cancel _ _ _ _ _ _ q312 q313 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q315 := Oom.fuse_both _ _ _ _ _ _ q314 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                                          have q316 := Oom.fuse_neg _ _ _ _ _ _ q315 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q311
                                                          have q317 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 506)
                                                          have q318 := Oom.fuse_cancel _ _ _ _ _ _ q317 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q319 := Oom.fuse_both _ _ _ _ _ _ q318 Oom.dotU (Int.negSucc 5) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                          have q320 := Oom.fuse_pos _ _ _ _ _ _ q319 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q86
                                                          have q321 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) rfl
                                                          have q322 := Oom.fuse_pos _ _ _ _ _ _ q321 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q320 q221
                                                          have q323 := Oom.fuse_cancel _ _ _ _ _ _ q223 q313 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                                          have q325 := Oom.fuse_neg _ _ _ _ _ _ q324 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q322
                                                          have q326 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q313 (Oom.dot (Int.ofNat 1) q155 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q313 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q153 q316 q325
                                                          have q327 := Oom.fuse_cancel _ _ _ _ _ _ q121 q313 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                                                          have q329 := Oom.fuse_pos _ _ _ _ _ _ q328 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q326)
                                                          have q330 := Oom.fuse_left _ _ _ _ _ _ q117 q313 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q331 := Oom.L (0 + (0 + 0 + 0) + q151)
                                                          have q332 := Oom.fuse_cancel _ _ _ _ _ _ q330 q331 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q333 := Oom.fuse_both _ _ _ _ _ _ q332 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q334 := Oom.fuse_neg _ _ _ _ _ _ q333 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q329
                                                          have q335 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + (0 + 0 + 0)))
                                                          have q336 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0)))
                                                          have q337 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                                          have q338 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q339 := Oom.fuse_pos _ _ _ _ _ _ q338 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                          have q340 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q339
                                                          have q341 := Oom.fuse_cancel _ _ _ _ _ _ q188 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q342 := Oom.fuse_both _ _ _ _ _ _ q341 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q343 := Oom.fuse_neg _ _ _ _ _ _ q342 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q193
                                                          have q344 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                            (And.right q337) q343 q340
                                                          have q345 := Oom.fuse_cancel _ _ _ _ _ _ q52 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q346 := Oom.fuse_both _ _ _ _ _ _ q345 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q347 := Oom.fuse_pos _ _ _ _ _ _ q346 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                            (Oom.FM.Forward.toHolds _ _ q344)
                                                          have q348 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) Oom.dotZ))) _ q347
                                                          have q349 := Oom.fuse_cancel _ _ _ _ _ _ q188 (Oom.L (0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q350 := Oom.fuse_both _ _ _ _ _ _ q349 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q351 := Oom.fuse_neg _ _ _ _ _ _ q350 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q193
                                                          have q352 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                            (And.right q336) q351 q348
                                                          have q353 := Oom.fuse_cancel _ _ _ _ _ _ q52 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q355 := Oom.fuse_pos _ _ _ _ _ _ q354 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q352)
                                                          have q356 := Oom.fuse_left _ _ _ _ _ _ q42 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 (Oom.L (0 + (0 + 0 + 0))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q358 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q359 := Oom.fuse_neg _ _ _ _ _ _ q358 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q355
                                                          have q360 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + (0 + 0 + 0))) (Oom.dot (Int.ofNat 1) (Oom.L
                                                            (0 + 0 + 0)) Oom.dotZ)))) _ _ (And.right (And.right q335)) q359 (@Oom.FM.Forward.constImp _ _ q339)
                                                          have q361 := Oom.fuse_cancel _ _ _ _ _ _ q52 (Oom.L (0 + (0 + 0 + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q362 := Oom.fuse_both _ _ _ _ _ _ q361 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q363 := Oom.fuse_pos _ _ _ _ _ _ q362 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                            (Oom.FM.Forward.toHolds _ _ q360)
                                                          have q364 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q331 (Oom.dot (Int.ofNat 1) q43 Oom.dotZ)))) _ q363
                                                          have q365 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q331 (Oom.dot (Int.ofNat 1) q313 Oom.dotZ)))) _ _ (And.right
                                                            (And.right q152)) q334 q364
                                                          have q366 := Oom.fuse_cancel _ _ _ _ _ _ q121 q331 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                                                          have q368 := Oom.fuse_pos _ _ _ _ _ _ q367 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q365)
                                                          have q369 := Oom.fuse_left _ _ _ _ _ _ q117 q331 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q370 := Oom.fuse_cancel _ _ _ _ _ _ q369 q104 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q371 := Oom.fuse_both _ _ _ _ _ _ q370 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q372 := Oom.fuse_neg _ _ _ _ _ _ q371 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q368
                                                          have q373 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q104 (Oom.dot (Int.ofNat 1) q331 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                            (peak_le q146)) q372
                                                          have q374 := Oom.fuse_pos _ _ _ _ _ _ q116 rfl rfl rfl true _ q130 (Oom.FM.Forward.toHolds _ _ q373)
                                                          have q375 := Oom.fuse_neg _ _ _ _ _ _ q112 rfl rfl rfl false false q374
                                                          have q376 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                          have q377 := Oom.fuse_right _ _ _ _ _ _ q376 q43 (Int.ofNat 2) (Int.negSucc 0) rfl
                                                          have q378 := Oom.fuse_cancel _ _ _ _ _ _ q377 q103 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q379 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 3) rfl
                                                          have q380 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 504)
                                                          have q381 := Oom.fuse_cancel _ _ _ _ _ _ q380 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.negSucc 3) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                          have q383 := Oom.fuse_pos _ _ _ _ _ _ q382 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q86
                                                          have q384 := Oom.fuse_neg _ _ _ _ _ _ q379 rfl rfl rfl false false q383
                                                          have q385 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q108 q375 q384)
                                                          have q386 := Oom.fuse_cancel _ _ _ _ _ _ q52 q43 (Int.negSucc 1) (Int.ofNat 2) rfl
                                                          have q387 := Oom.fuse_cancel _ _ _ _ _ _ q386 q103 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q388 := Oom.fuse_both _ _ _ _ _ _ q387 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                                                          have q389 := Oom.fuse_pos _ _ _ _ _ _ q388 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q385
                                                          have q390 := Oom.fuse_left _ _ _ _ _ _ q96 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q391 := @Oom.L (@Finset.sum q3.A ℕ _ (@Finset.univ q3.A (Fintype.ofFinite q3.A)) (fun (i : q3.A) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat
                                                            (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + (OfNat.ofNat (nat_lit 16) * max (span fun (s : Key q3.A E.w E.b) => head E i) (span fun (s : Key q3.A E.w E.b) =>
                                                            (s.width i).val) + OfNat.ofNat (nat_lit 1))))
                                                          have q392 := Oom.fuse_cancel _ _ _ _ _ _ q390 q391 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q394 := Oom.fuse_neg _ _ _ _ _ _ q393 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q389
                                                          have q395 := @Oom.sum_bound q3.A (Fintype.ofFinite q3.A) (fun (i : q3.A) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
                                                            (nat_lit 0)) + (OfNat.ofNat (nat_lit 16) * max (span fun (s : Key q3.A E.w E.b) => head E i) (span fun (s : Key q3.A E.w E.b) => (s.width i).val) + OfNat.ofNat (nat_lit 1)))
                                                          have q396 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q391 (Oom.dot (Int.ofNat 1) q103 Oom.dotZ)))) _
                                                            (Oom.Laws.L_leRow _ _ q395) q394
                                                          have q397 := Oom.fuse_cancel _ _ _ _ _ _ q386 q391 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q398 := Oom.fuse_both _ _ _ _ _ _ q397 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                                                          have q399 := Oom.fuse_pos _ _ _ _ _ _ q398 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q396)
                                                          have q400 := Oom.fuse_left _ _ _ _ _ _ q96 q391 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q401 := Oom.fuse_cancel _ _ _ _ _ _ q400 q97 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q402 := Oom.fuse_both _ _ _ _ _ _ q401 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q403 := Oom.fuse_neg _ _ _ _ _ _ q402 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q399
                                                          have q404 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q97 (Oom.dot (Int.ofNat 1) q391 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q6 _
                                                            (@Oom.eq_le q6 _ rfl)) q403
                                                          have q405 := Oom.fuse_cancel _ _ _ _ _ _ q386 q97 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q406 := Oom.fuse_both _ _ _ _ _ _ q405 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                                                          have q407 := Oom.fuse_pos _ _ _ _ _ _ q406 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q404)
                                                          have q408 := Oom.fuse_neg _ _ _ _ _ _ q100 rfl rfl rfl false false q407
                                                          have q409 := Oom.fuse_cancel _ _ _ _ _ _ q109 q60 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q410 := Oom.fuse_both _ _ _ _ _ _ q409 Oom.dotU (Int.ofNat 1) (Int.ofNat 8) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q411 := Oom.fuse_cancel _ _ _ _ _ _ q113 (Oom.L q7) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q412 := Oom.fuse_both _ _ _ _ _ _ q411 Oom.dotU (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 6) rfl
                                                          have q413 := Oom.fuse_pos _ _ _ _ _ _ q412 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q304 (Oom.FM.Forward.toHolds _ _ q127)
                                                          have q414 := Oom.fuse_neg _ _ _ _ _ _ q410 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q413
                                                          have q415 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q60 (Oom.dot (Int.ofNat 1) q97 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q60 q105))) _ q95 q408 q414
                                                          have q416 := Oom.fuse_pos _ _ _ _ _ _ q62 rfl rfl rfl true _ q94 (Oom.FM.Forward.toHolds _ _ q415)
                                                          have q417 := Oom.fuse_left _ _ _ _ _ _ q46 q60 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q418 := Oom.fuse_cancel _ _ _ _ _ _ q417 q47 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q419 := Oom.fuse_both _ _ _ _ _ _ q418 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                          have q420 := Oom.fuse_neg _ _ _ _ _ _ q419 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q416
                                                          have q421 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q38))
                                                          have q422 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q37))
                                                          have q423 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 11) (Int.ofNat 5495)
                                                          have q424 := Oom.fuse_cancel _ _ _ _ _ _ q423 q43 (Int.negSucc 10) (Int.ofNat 1) rfl
                                                          have q425 := Oom.fuse_both _ _ _ _ _ _ q424 Oom.dotU (Int.ofNat 5) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                          have q426 := Oom.fuse_pos _ _ _ _ _ _ q425 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q86
                                                          have q427 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                                                          have q428 := Oom.fuse_pos _ _ _ _ _ _ q427 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q426 (Oom.FM.Forward.toHolds _ _ q90)
                                                          have q429 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q21))
                                                          have q430 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q15))
                                                          have q431 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q14))
                                                          let q433 := Oom.L q13
                                                          let q434 := Oom.L q12
                                                          have q437 := fun (q432 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q433 (Oom.dot (Int.ofNat 1) q434 (Oom.dot (Int.ofNat 1) (Oom.L q10) Oom.dotZ)))))
                                                            (q435 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q433 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q13))
                                                            (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q433 _ _ _ (@Oom.Order.step _ _ _ q434 _ _ rfl) rfl) q432) q435
                                                          have q438 := Oom.fuse_left _ _ _ _ _ _ q96 (Oom.L q10) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q439 := Oom.fuse_left _ _ _ _ _ _ q438 q434 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q440 := Oom.fuse_cancel _ _ _ _ _ _ q439 q433 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q441 := Oom.fuse_both _ _ _ _ _ _ q440 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q442 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Finset.card_univ q3.A q3.finA))
                                                          have q443 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Oom.fcard q3.A q3.finA))
                                                          have q444 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L q7) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q445 := Oom.fuse_cancel _ _ _ _ _ _ q444 (Oom.L (Fintype.card q3.A)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q446 := Oom.fuse_both _ _ _ _ _ _ q445 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q447 := Oom.fuse_neg _ _ _ _ _ _ q446 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q130
                                                          have q448 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Fintype.card q3.A)) q105))) _ q443 q447
                                                          have q449 := Oom.fuse_cancel _ _ _ _ _ _ q121 (Oom.L (Fintype.card q3.A)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q450 := Oom.fuse_both _ _ _ _ _ _ q449 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q451 := Oom.fuse_pos _ _ _ _ _ _ q450 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q448)
                                                          have q452 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L (Fintype.card q3.A)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q453 := Oom.fuse_cancel _ _ _ _ _ _ q452 (Oom.L q10) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q454 := Oom.fuse_both _ _ _ _ _ _ q453 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q455 := Oom.fuse_neg _ _ _ _ _ _ q454 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q451
                                                          have q456 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q10) (Oom.dot (Int.ofNat 1) (Oom.L
                                                            (Fintype.card q3.A)) Oom.dotZ)))) _ q442 q455
                                                          have q457 := Oom.fuse_cancel _ _ _ _ _ _ q121 (Oom.L q10) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q458 := Oom.fuse_both _ _ _ _ _ _ q457 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q459 := Oom.fuse_pos _ _ _ _ _ _ q458 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q456)
                                                          let q461 := Oom.L q11
                                                          have q464 := fun (q460 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q434 (Oom.dot (Int.ofNat 1) q461 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))))
                                                            (q462 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q434 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q12))
                                                            (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q434 _ _ _ (@Oom.Order.step _ _ _ q461 _ _ rfl) rfl) q460) q462
                                                          let q465 := peak fun (s : Key q3.A E.w E.b) => ∑ a : q3.A, (s.width a).val
                                                          let q466 := Nat.clog 2 q465
                                                          let q467 := max q466 (Nat.clog 2 1)
                                                          have q468 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q467 + 1)))
                                                          have q475 := fun (q469 : Key q3.A E.w E.b) => have q470 := (@Oom.sum_bound q3.A q3.finA (fun a => (q469.width a).val) :); have q473 := (fun (q471 : q3.A) => Nat.le_trans
                                                            (Nat.le_of_lt (@Oom.fin_lt q5 (q469.width q471))) (Nat.le_refl q5) :); have q474 := (Oom.Push.mul _ _ _ _ (Nat.le_refl q7) (peak_le q473) :); (Nat.le_trans q470 q474 :)
                                                          have q476 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q475))
                                                          let q477 := Nat.clog 2 q7
                                                          have q478 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q477 + q147))
                                                          let q479 := Oom.L q477
                                                          have q480 := Oom.fuse_cancel _ _ _ _ _ _ q444 q479 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q481 := Oom.fuse_both _ _ _ _ _ _ q480 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q482 := Oom.fuse_neg _ _ _ _ _ _ q481 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q130
                                                          have q483 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q479 q105))) _ (Oom.Laws.L_leRow _ _ (Oom.C.self q7)) q482
                                                          have q484 := Oom.fuse_cancel _ _ _ _ _ _ q121 q479 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q485 := Oom.fuse_both _ _ _ _ _ _ q484 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q486 := Oom.fuse_pos _ _ _ _ _ _ q485 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl)
                                                            (Oom.FM.Forward.toHolds _ _ q483)
                                                          have q487 := Oom.fuse_left _ _ _ _ _ _ q117 q479 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q488 := Oom.L (q477 + q147)
                                                          have q489 := Oom.fuse_cancel _ _ _ _ _ _ q487 q488 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q490 := Oom.fuse_both _ _ _ _ _ _ q489 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q491 := Oom.fuse_neg _ _ _ _ _ _ q490 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q486
                                                          let q492 := Oom.dot (Int.ofNat 1) q479 Oom.dotZ
                                                          have q493 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q488 q492))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                            (Int.negSucc 0) q488 q255))) _ (And.left q478) q491 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ q255 _ _ q239 q488 _ _ (@Eq.refl ℤ
                                                            (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q259)
                                                          have q494 := Oom.fuse_cancel _ _ _ _ _ _ q121 q488 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q495 := Oom.fuse_both _ _ _ _ _ _ q494 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q496 := Oom.fuse_pos _ _ _ _ _ _ q495 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q493)
                                                          have q497 := Oom.fuse_left _ _ _ _ _ _ q117 q488 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q498 := Oom.L (Nat.clog 2 (q7 * q5))
                                                          have q499 := Oom.fuse_cancel _ _ _ _ _ _ q497 q498 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q500 := Oom.fuse_both _ _ _ _ _ _ q499 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q501 := Oom.fuse_neg _ _ _ _ _ _ q500 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q496
                                                          have q502 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q498 (Oom.dot (Int.ofNat 1) q488 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.C.mul q7 q5)) q501
                                                          have q503 := Oom.fuse_cancel _ _ _ _ _ _ q121 q498 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q504 := Oom.fuse_both _ _ _ _ _ _ q503 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q505 := Oom.fuse_pos _ _ _ _ _ _ q504 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q502)
                                                          have q506 := Oom.fuse_left _ _ _ _ _ _ q117 q498 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q507 := Oom.L q466
                                                          have q508 := Oom.fuse_cancel _ _ _ _ _ _ q506 q507 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q509 := Oom.fuse_both _ _ _ _ _ _ q508 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q510 := Oom.fuse_neg _ _ _ _ _ _ q509 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q505
                                                          have q511 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q507 (Oom.dot (Int.ofNat 1) q498 Oom.dotZ)))) _ q476 q510
                                                          have q512 := Oom.fuse_cancel _ _ _ _ _ _ q121 q507 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q513 := Oom.fuse_both _ _ _ _ _ _ q512 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q514 := Oom.fuse_pos _ _ _ _ _ _ q513 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q511)
                                                          have q515 := Oom.fuse_left _ _ _ _ _ _ q117 q507 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q516 := Oom.L q467
                                                          have q517 := Oom.fuse_cancel _ _ _ _ _ _ q515 q516 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q518 := Oom.fuse_both _ _ _ _ _ _ q517 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q519 := Oom.fuse_neg _ _ _ _ _ _ q518 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q514
                                                          have q520 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 503)
                                                          have q521 := Oom.fuse_cancel _ _ _ _ _ _ q520 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q522 := Oom.fuse_both _ _ _ _ _ _ q521 Oom.dotU (Int.negSucc 2) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                          have q523 := Oom.fuse_pos _ _ _ _ _ _ q522 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q86
                                                          have q524 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.negSucc 1) (Int.negSucc 0) (Int.negSucc 2) rfl
                                                          have q525 := Oom.fuse_pos _ _ _ _ _ _ q524 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q523 (Oom.FM.Forward.toHolds _ _ q195)
                                                          have q526 := Oom.fuse_cancel _ _ _ _ _ _ q200 q516 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q527 := Oom.fuse_both _ _ _ _ _ _ q526 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q528 := Oom.fuse_neg _ _ _ _ _ _ q527 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q525
                                                          have q529 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q516 (Oom.dot (Int.ofNat 1) q507 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q516 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q467)) q519 q528
                                                          have q530 := Oom.fuse_cancel _ _ _ _ _ _ q121 q516 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q531 := Oom.fuse_both _ _ _ _ _ _ q530 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q532 := Oom.fuse_pos _ _ _ _ _ _ q531 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q529)
                                                          have q533 := Oom.fuse_left _ _ _ _ _ _ q117 q516 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q534 := Oom.L (q467 + 1)
                                                          have q535 := Oom.fuse_cancel _ _ _ _ _ _ q533 q534 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q536 := Oom.fuse_both _ _ _ _ _ _ q535 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q537 := Oom.fuse_neg _ _ _ _ _ _ q536 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q532
                                                          have q538 := Oom.fuse_cancel _ _ _ _ _ _ q223 q534 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q539 := Oom.fuse_both _ _ _ _ _ _ q538 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q540 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                                                          have q541 := Oom.fuse_pos _ _ _ _ _ _ q540 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q248 q221
                                                          have q542 := Oom.fuse_neg _ _ _ _ _ _ q539 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q541
                                                          have q543 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q534 (Oom.dot (Int.ofNat 1) q516 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q534 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q468 q537 q542
                                                          have q544 := Oom.fuse_cancel _ _ _ _ _ _ q121 q534 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q545 := Oom.fuse_both _ _ _ _ _ _ q544 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                          have q546 := Oom.fuse_pos _ _ _ _ _ _ q545 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q543)
                                                          have q547 := Oom.fuse_left _ _ _ _ _ _ q117 q534 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q548 := Oom.L (Nat.clog 2 (q465 + 1))
                                                          have q549 := Oom.fuse_cancel _ _ _ _ _ _ q547 q548 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q550 := Oom.fuse_both _ _ _ _ _ _ q549 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q551 := Oom.fuse_neg _ _ _ _ _ _ q550 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q546
                                                          have q552 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q548 (Oom.dot (Int.ofNat 1) q534 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.C.add _ _)) q551
                                                          have q553 := Oom.fuse_cancel _ _ _ _ _ _ q121 q548 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q554 := Oom.fuse_both _ _ _ _ _ _ q553 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                          have q555 := Oom.fuse_pos _ _ _ _ _ _ q554 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q552)
                                                          have q556 := Oom.fuse_left _ _ _ _ _ _ q117 q548 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q557 := Oom.fuse_cancel _ _ _ _ _ _ q556 q461 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q558 := Oom.fuse_both _ _ _ _ _ _ q557 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q559 := Oom.fuse_neg _ _ _ _ _ _ q558 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q555
                                                          have q560 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q461 (Oom.dot (Int.ofNat 1) q548 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q11 _
                                                            (@Oom.eq_le q11 _ rfl)) q559
                                                          have q561 := Oom.fuse_cancel _ _ _ _ _ _ q293 q461 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q562 := Oom.fuse_both _ _ _ _ _ _ q561 Oom.dotU (Int.negSucc 6) (Int.ofNat 3) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                          have q563 := Oom.fuse_pos _ _ _ _ _ _ q562 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q298 (Oom.FM.Forward.toHolds _ _ q560)
                                                          have q564 := Oom.fuse_left _ _ _ _ _ _ q160 q461 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q565 := Oom.fuse_cancel _ _ _ _ _ _ q564 q434 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q566 := Oom.fuse_both _ _ _ _ _ _ q565 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q567 := Oom.fuse_neg _ _ _ _ _ _ q566 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q563
                                                          have q568 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 508)
                                                          have q569 := Oom.fuse_cancel _ _ _ _ _ _ q568 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q570 := Oom.fuse_both _ _ _ _ _ _ q569 Oom.dotU (Int.negSucc 7) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                          have q571 := Oom.fuse_pos _ _ _ _ _ _ q570 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q86
                                                          have q572 := Oom.fuse_cancel _ _ _ _ _ _ q117 q434 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q573 := Oom.fuse_both _ _ _ _ _ _ q572 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 7) rfl
                                                          have q574 := Oom.fuse_neg _ _ _ _ _ _ q573 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q571
                                                          have q575 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q464 q567 q574)
                                                          have q576 := Oom.fuse_left _ _ _ _ _ _ q113 (Oom.L q10) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q577 := Oom.fuse_cancel _ _ _ _ _ _ q576 q434 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q578 := Oom.fuse_both _ _ _ _ _ _ q577 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q579 := Oom.fuse_pos _ _ _ _ _ _ q578 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q459 q575
                                                          have q580 := Oom.fuse_neg _ _ _ _ _ _ q441 rfl rfl rfl false false q579
                                                          have q581 := Oom.FM.Forward.lift2 _ _ _ q437 q580 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q377 q433 _ _ (@Eq.refl ℤ
                                                            (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q383)
                                                          have q582 := Oom.fuse_cancel _ _ _ _ _ _ q386 q433 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q583 := Oom.fuse_both _ _ _ _ _ _ q582 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                                                          have q584 := Oom.fuse_pos _ _ _ _ _ _ q583 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q581)
                                                          have q585 := Oom.fuse_left _ _ _ _ _ _ q96 q433 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q586 := Oom.L q14
                                                          have q587 := Oom.fuse_cancel _ _ _ _ _ _ q585 q586 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q588 := Oom.fuse_both _ _ _ _ _ _ q587 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q589 := Oom.fuse_neg _ _ _ _ _ _ q588 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q584
                                                          let q590 := peak fun (i : q3.A) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
                                                          have q591 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q7 * q590))
                                                          have q593 := peak_le (fun (q592 : q3.A) => Nat.le_refl (0 + 0 + 0))
                                                          have q594 := Oom.fuse_cancel _ _ _ _ _ _ q356 (Oom.L q590) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q595 := Oom.fuse_both _ _ _ _ _ _ q594 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q596 := Oom.fuse_neg _ _ _ _ _ _ q595 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q355
                                                          have q597 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q590) (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + 0)) Oom.dotZ)))) _
                                                            (Oom.Laws.L_leRow _ _ q593) q596
                                                          have q598 := Oom.fuse_cancel _ _ _ _ _ _ q52 (Oom.L q590) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q599 := Oom.fuse_both _ _ _ _ _ _ q598 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q600 := Oom.fuse_pos _ _ _ _ _ _ q599 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                            (Oom.FM.Forward.toHolds _ _ q597)
                                                          let q601 := Oom.L (q7 * q590)
                                                          let q602 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q601 Oom.dotZ)
                                                          have q603 := Oom.FM.Forward.constImp (Oom.Miss false q602) _ q600
                                                          have q604 := Oom.FM.Forward.lift2 (Oom.Miss false q602) _ _ (And.right (And.right q591)) (@Oom.FM.Forward.trivialImp _) q603
                                                          have q605 := Oom.fuse_cancel _ _ _ _ _ _ q52 q601 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q606 := Oom.fuse_both _ _ _ _ _ _ q605 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                          have q607 := Oom.fuse_pos _ _ _ _ _ _ q606 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q604)
                                                          have q608 := Oom.fuse_left _ _ _ _ _ _ q42 q601 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q609 := Oom.fuse_cancel _ _ _ _ _ _ q608 (Oom.L q9) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q610 := Oom.fuse_both _ _ _ _ _ _ q609 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q611 := Oom.fuse_neg _ _ _ _ _ _ q610 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q607
                                                          have q612 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q9) (Oom.dot (Int.ofNat 1) q601 Oom.dotZ)))) _
                                                            (@Oom.Laws.L_leRow q9 _ (@Oom.sum_bound _ _ _)) q611
                                                          have q613 := Oom.fuse_cancel _ _ _ _ _ _ q52 (Oom.L q9) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q614 := Oom.fuse_both _ _ _ _ _ _ q613 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q615 := Oom.fuse_pos _ _ _ _ _ _ q614 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                            (Oom.FM.Forward.toHolds _ _ q612)
                                                          let q616 := Oom.dot (Int.ofNat 2) q43 Oom.dotZ
                                                          have q617 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q586 q616))) _ q615
                                                          have q618 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q586 (Oom.dot (Int.ofNat 1) q433 Oom.dotZ)))) _ _
                                                            (And.right q431) q589 q617
                                                          have q619 := Oom.fuse_cancel _ _ _ _ _ _ q386 q586 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q620 := Oom.fuse_both _ _ _ _ _ _ q619 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                                                          have q621 := Oom.fuse_pos _ _ _ _ _ _ q620 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q618)
                                                          have q622 := Oom.fuse_left _ _ _ _ _ _ q96 q586 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q623 := Oom.L q15
                                                          have q624 := Oom.fuse_cancel _ _ _ _ _ _ q622 q623 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q625 := Oom.fuse_both _ _ _ _ _ _ q624 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q626 := Oom.fuse_neg _ _ _ _ _ _ q625 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q621
                                                          have q627 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q623 (Oom.dot (Int.ofNat 1) q586 Oom.dotZ)))) _ _ (And.left q430) q626
                                                            (@Oom.FM.Forward.constImp _ _ q339)
                                                          have q628 := Oom.fuse_cancel _ _ _ _ _ _ q386 q623 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q629 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                                                          have q630 := Oom.fuse_pos _ _ _ _ _ _ q629 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q627)
                                                          have q631 := Oom.fuse_left _ _ _ _ _ _ q96 q623 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q632 := Oom.L q21
                                                          have q633 := Oom.fuse_cancel _ _ _ _ _ _ q631 q632 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q634 := Oom.fuse_both _ _ _ _ _ _ q633 Oom.dotU (Int.ofNat 1) (Int.ofNat 8) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q635 := Oom.fuse_neg _ _ _ _ _ _ q634 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q630
                                                          have q636 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 499)
                                                          have q637 := Oom.fuse_cancel _ _ _ _ _ _ q636 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q638 := Oom.fuse_both _ _ _ _ _ _ q637 Oom.dotU (Int.ofNat 1) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                          have q639 := Oom.fuse_pos _ _ _ _ _ _ q638 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q86
                                                          have q640 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q20))
                                                          let q642 := Oom.L q19
                                                          let q643 := Oom.L q18
                                                          have q646 := fun (q641 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q642 (Oom.dot (Int.ofNat 1) q643 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))))
                                                            (q644 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q642 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q19))
                                                            (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q642 _ _ _ (@Oom.Order.step _ _ _ q643 _ _ rfl) rfl) q641) q644
                                                          have q647 := Oom.fuse_left _ _ _ _ _ _ q117 q461 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q648 := Oom.fuse_cancel _ _ _ _ _ _ q647 q643 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q649 := Oom.fuse_both _ _ _ _ _ _ q648 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q650 := Oom.fuse_cancel _ _ _ _ _ _ q121 q461 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q651 := Oom.fuse_both _ _ _ _ _ _ q650 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                          have q652 := Oom.fuse_pos _ _ _ _ _ _ q651 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q560)
                                                          have q653 := Oom.fuse_neg _ _ _ _ _ _ q649 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q652
                                                          let q654 := peak fun (s : Key q3.A E.w E.b) => q16 * Request.mass E.r
                                                          let q655 := Nat.clog 2 q654
                                                          let q656 := max q655 (Nat.clog 2 1)
                                                          have q657 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q656 + 1)))
                                                          have q659 := fun (q658 : Key q3.A E.w E.b) => Nat.le_refl (q16 * Request.mass E.r)
                                                          have q660 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q659))
                                                          let q661 := Nat.clog 2 q16
                                                          let q662 := Nat.clog 2 (Request.mass E.r)
                                                          have q663 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q661 + q662))
                                                          have q664 := Oom.fuse_cancel _ _ _ _ _ _ q118 (Oom.L q16) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q665 := Oom.fuse_both _ _ _ _ _ _ q664 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q666 := Oom.fuse_neg _ _ _ _ _ _ q665 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q125
                                                          have q667 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q16) (Oom.dot (Int.ofNat 1) (Oom.L
                                                            (Job.base E.toJob)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (baseN E)) q666
                                                          have q668 := Oom.fuse_cancel _ _ _ _ _ _ q121 (Oom.L q16) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q669 := Oom.fuse_both _ _ _ _ _ _ q668 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q670 := Oom.fuse_pos _ _ _ _ _ _ q669 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q667)
                                                          have q671 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L q16) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q672 := Oom.fuse_cancel _ _ _ _ _ _ q671 (Oom.L q661) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q673 := Oom.fuse_both _ _ _ _ _ _ q672 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q674 := Oom.fuse_neg _ _ _ _ _ _ q673 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q670
                                                          have q675 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q661) (Oom.dot (Int.ofNat 1) (Oom.L q16) Oom.dotZ)))) _
                                                            (Oom.Laws.L_leRow _ _ (Oom.C.self q16)) q674
                                                          have q676 := Oom.fuse_cancel _ _ _ _ _ _ q121 (Oom.L q661) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q677 := Oom.fuse_both _ _ _ _ _ _ q676 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q678 := Oom.fuse_pos _ _ _ _ _ _ q677 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q675)
                                                          have q679 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L q661) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q680 := Oom.L (q661 + q662)
                                                          have q681 := Oom.fuse_cancel _ _ _ _ _ _ q679 q680 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q682 := Oom.fuse_both _ _ _ _ _ _ q681 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q683 := Oom.fuse_neg _ _ _ _ _ _ q682 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q678
                                                          have q684 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (mass E))
                                                          have q685 := Oom.fuse_cancel _ _ _ _ _ _ q178 (Oom.L q662) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q686 := Oom.fuse_both _ _ _ _ _ _ q685 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q687 := Oom.fuse_neg _ _ _ _ _ _ q686 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q177
                                                          have q688 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q662) q204))) _ q684 q687
                                                          have q689 := Oom.fuse_cancel _ _ _ _ _ _ q121 (Oom.L q662) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q690 := Oom.fuse_both _ _ _ _ _ _ q689 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q691 := Oom.fuse_pos _ _ _ _ _ _ q690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q688)
                                                          have q692 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L q662) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q693 := Oom.fuse_cancel _ _ _ _ _ _ q692 q680 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q694 := Oom.fuse_both _ _ _ _ _ _ q693 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q695 := Oom.fuse_neg _ _ _ _ _ _ q694 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q691
                                                          have q696 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q680 (Oom.dot (Int.ofNat 1) (Oom.L q661) Oom.dotZ)))) (Oom.Miss false
                                                            (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q680 (Oom.dot (Int.ofNat 1) (Oom.L q662) Oom.dotZ)))) _ (And.left q663) q683 q695
                                                          have q697 := Oom.fuse_cancel _ _ _ _ _ _ q121 q680 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q698 := Oom.fuse_both _ _ _ _ _ _ q697 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q699 := Oom.fuse_pos _ _ _ _ _ _ q698 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q696)
                                                          have q700 := Oom.fuse_left _ _ _ _ _ _ q117 q680 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q701 := Oom.L (Nat.clog 2 (q16 * Request.mass E.r))
                                                          have q702 := Oom.fuse_cancel _ _ _ _ _ _ q700 q701 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q703 := Oom.fuse_both _ _ _ _ _ _ q702 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q704 := Oom.fuse_neg _ _ _ _ _ _ q703 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q699
                                                          have q705 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q701 (Oom.dot (Int.ofNat 1) q680 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.C.mul q16 _)) q704
                                                          have q706 := Oom.fuse_cancel _ _ _ _ _ _ q121 q701 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q707 := Oom.fuse_both _ _ _ _ _ _ q706 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q708 := Oom.fuse_pos _ _ _ _ _ _ q707 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q705)
                                                          have q709 := Oom.fuse_left _ _ _ _ _ _ q117 q701 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q710 := Oom.L q655
                                                          have q711 := Oom.fuse_cancel _ _ _ _ _ _ q709 q710 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q712 := Oom.fuse_both _ _ _ _ _ _ q711 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q713 := Oom.fuse_neg _ _ _ _ _ _ q712 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q708
                                                          have q714 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q710 (Oom.dot (Int.ofNat 1) q701 Oom.dotZ)))) _ q660 q713
                                                          have q715 := Oom.fuse_cancel _ _ _ _ _ _ q121 q710 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q716 := Oom.fuse_both _ _ _ _ _ _ q715 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q717 := Oom.fuse_pos _ _ _ _ _ _ q716 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q714)
                                                          have q718 := Oom.fuse_left _ _ _ _ _ _ q117 q710 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q719 := Oom.L q656
                                                          have q720 := Oom.fuse_cancel _ _ _ _ _ _ q718 q719 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q721 := Oom.fuse_both _ _ _ _ _ _ q720 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q722 := Oom.fuse_neg _ _ _ _ _ _ q721 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q717
                                                          have q723 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q719 (Oom.dot (Int.ofNat 1) q710 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q719 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q656)) q722
                                                            (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q200 q719 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0)))
                                                            (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q250)
                                                          have q724 := Oom.fuse_cancel _ _ _ _ _ _ q121 q719 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q725 := Oom.fuse_both _ _ _ _ _ _ q724 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q726 := Oom.fuse_pos _ _ _ _ _ _ q725 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q723)
                                                          have q727 := Oom.fuse_left _ _ _ _ _ _ q117 q719 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q728 := Oom.L (q656 + 1)
                                                          have q729 := Oom.fuse_cancel _ _ _ _ _ _ q727 q728 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q730 := Oom.fuse_both _ _ _ _ _ _ q729 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q731 := Oom.fuse_neg _ _ _ _ _ _ q730 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q726
                                                          have q732 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q728 (Oom.dot (Int.ofNat 1) q719 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q728 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q657 q731 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                                                            (@Oom.fuse_cancel _ _ _ _ _ _ q223 q728 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                            (@Eq.refl Bool true) _ _ q273)
                                                          have q733 := Oom.fuse_cancel _ _ _ _ _ _ q121 q728 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q734 := Oom.fuse_both _ _ _ _ _ _ q733 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q735 := Oom.fuse_pos _ _ _ _ _ _ q734 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q732)
                                                          have q736 := Oom.fuse_left _ _ _ _ _ _ q117 q728 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q737 := Oom.L (Nat.clog 2 (q654 + 1))
                                                          have q738 := Oom.fuse_cancel _ _ _ _ _ _ q736 q737 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q739 := Oom.fuse_both _ _ _ _ _ _ q738 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q740 := Oom.fuse_neg _ _ _ _ _ _ q739 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q735
                                                          have q741 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q737 (Oom.dot (Int.ofNat 1) q728 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.C.add _ _)) q740
                                                          have q742 := Oom.fuse_cancel _ _ _ _ _ _ q121 q737 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q743 := Oom.fuse_both _ _ _ _ _ _ q742 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q744 := Oom.fuse_pos _ _ _ _ _ _ q743 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q741)
                                                          have q745 := Oom.fuse_left _ _ _ _ _ _ q117 q737 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q746 := Oom.L q17
                                                          have q747 := Oom.fuse_cancel _ _ _ _ _ _ q745 q746 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q748 := Oom.fuse_both _ _ _ _ _ _ q747 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q749 := Oom.fuse_neg _ _ _ _ _ _ q748 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q744
                                                          have q750 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q746 (Oom.dot (Int.ofNat 1) q737 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q17 _
                                                            (@Oom.eq_le q17 _ rfl)) q749
                                                          have q751 := Oom.fuse_cancel _ _ _ _ _ _ q121 q746 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q752 := Oom.fuse_both _ _ _ _ _ _ q751 Oom.dotU (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) rfl
                                                          have q753 := Oom.fuse_pos _ _ _ _ _ _ q752 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl)
                                                            (Oom.FM.Forward.toHolds _ _ q750)
                                                          have q754 := Oom.fuse_left _ _ _ _ _ _ q117 q746 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q755 := Oom.fuse_cancel _ _ _ _ _ _ q754 q643 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q756 := Oom.fuse_both _ _ _ _ _ _ q755 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q757 := Oom.fuse_neg _ _ _ _ _ _ q756 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q753
                                                          have q758 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q643 (Oom.dot (Int.ofNat 1) q461 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q643 (Oom.dot (Int.ofNat 1) q746 Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q18)) q653 q757
                                                          have q759 := Oom.fuse_cancel _ _ _ _ _ _ q293 q643 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q760 := Oom.fuse_both _ _ _ _ _ _ q759 Oom.dotU (Int.negSucc 6) (Int.ofNat 3) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                          have q761 := Oom.fuse_pos _ _ _ _ _ _ q760 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q298 (Oom.FM.Forward.toHolds _ _ q758)
                                                          have q762 := Oom.fuse_left _ _ _ _ _ _ q160 q643 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q763 := Oom.fuse_cancel _ _ _ _ _ _ q762 q642 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q764 := Oom.fuse_both _ _ _ _ _ _ q763 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q765 := Oom.fuse_neg _ _ _ _ _ _ q764 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q761
                                                          have q766 := Oom.FM.Forward.lift2 _ _ _ q646 q765 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q117 q642 _ _ (@Eq.refl ℤ
                                                            (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q571)
                                                          have q767 := Oom.fuse_cancel _ _ _ _ _ _ q121 q642 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q768 := Oom.fuse_both _ _ _ _ _ _ q767 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                                                          have q769 := Oom.fuse_pos _ _ _ _ _ _ q768 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q766)
                                                          have q770 := Oom.fuse_left _ _ _ _ _ _ q117 q642 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q771 := Oom.L q20
                                                          have q772 := Oom.fuse_cancel _ _ _ _ _ _ q770 q771 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q773 := Oom.fuse_both _ _ _ _ _ _ q772 Oom.dotU (Int.ofNat 1) (Int.ofNat 8) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q774 := Oom.fuse_neg _ _ _ _ _ _ q773 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q769
                                                          have q775 := Oom.fuse_cancel _ _ _ _ _ _ q223 q771 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q776 := Oom.fuse_both _ _ _ _ _ _ q775 Oom.dotU (Int.ofNat 1) (Int.ofNat 8) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q777 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.negSucc 6) (Int.ofNat 0) (Int.negSucc 6) rfl
                                                          have q778 := Oom.fuse_pos _ _ _ _ _ _ q777 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q304 q221
                                                          have q779 := Oom.fuse_neg _ _ _ _ _ _ q776 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q778
                                                          have q780 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q771 (Oom.dot (Int.ofNat 1) q642 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q771 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q640 q774 q779
                                                          have q781 := Oom.fuse_cancel _ _ _ _ _ _ q113 q771 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q782 := Oom.fuse_both _ _ _ _ _ _ q781 Oom.dotU (Int.negSucc 6) (Int.ofNat 8) (Int.ofNat 1) rfl
                                                          have q783 := Oom.fuse_pos _ _ _ _ _ _ q782 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q639 (Oom.FM.Forward.toHolds _ _ q780)
                                                          have q784 := Oom.fuse_left _ _ _ _ _ _ q96 q771 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q785 := Oom.fuse_cancel _ _ _ _ _ _ q784 q632 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q786 := Oom.fuse_both _ _ _ _ _ _ q785 Oom.dotU (Int.ofNat 1) (Int.ofNat 8) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q787 := Oom.fuse_neg _ _ _ _ _ _ q786 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q783
                                                          have q788 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q632 (Oom.dot (Int.ofNat 1) q623 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q632 (Oom.dot (Int.ofNat 1) q771 Oom.dotZ)))) _ q429 q635 q787
                                                          have q789 := Oom.fuse_cancel _ _ _ _ _ _ q59 q632 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q790 := Oom.fuse_both _ _ _ _ _ _ q789 Oom.dotU (Int.negSucc 2) (Int.ofNat 8) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                                                          have q791 := Oom.fuse_pos _ _ _ _ _ _ q790 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q428 (Oom.FM.Forward.toHolds _ _ q788)
                                                          let q792 := Oom.L q37
                                                          have q793 := Oom.fuse_left _ _ _ _ _ _ q46 q632 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q794 := Oom.fuse_cancel _ _ _ _ _ _ q793 q792 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q795 := Oom.fuse_both _ _ _ _ _ _ q794 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q796 := Oom.fuse_neg _ _ _ _ _ _ q795 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q791
                                                          have q797 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q36))
                                                          have q798 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q35))
                                                          have q799 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 11) (Int.ofNat 5493)
                                                          have q800 := Oom.fuse_cancel _ _ _ _ _ _ q799 q43 (Int.negSucc 10) (Int.ofNat 1) rfl
                                                          have q801 := Oom.fuse_both _ _ _ _ _ _ q800 Oom.dotU (Int.ofNat 7) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                          have q802 := Oom.fuse_pos _ _ _ _ _ _ q801 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q86
                                                          have q803 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
                                                          have q804 := Oom.fuse_pos _ _ _ _ _ _ q803 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q802 (Oom.FM.Forward.toHolds _ _ q90)
                                                          have q805 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q31))
                                                          have q806 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q27))
                                                          have q807 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q26))
                                                          let q809 := Oom.L q25
                                                          let q810 := Oom.L q24
                                                          have q813 := fun (q808 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q809 (Oom.dot (Int.ofNat 1) q810 (Oom.dot (Int.ofNat 1) (Oom.L q10) Oom.dotZ)))))
                                                            (q811 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q809 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q25))
                                                            (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q809 _ _ _ (@Oom.Order.step _ _ _ q810 _ _ rfl) rfl) q808) q811
                                                          let q815 := Oom.L q23
                                                          have q818 := fun (q814 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q810 (Oom.dot (Int.ofNat 1) q815 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))))
                                                            (q816 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q810 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q24))
                                                            (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q810 _ _ _ (@Oom.Order.step _ _ _ q815 _ _ rfl) rfl) q814) q816
                                                          let q819 := peak fun (s : Key q3.A E.w E.b) => ∑ a : q3.A, if q3.cost a = OfNat.ofNat (nat_lit 0) then (s.width a).val else OfNat.ofNat (nat_lit 0)
                                                          let q820 := Nat.clog 2 q819
                                                          let q821 := max q820 (Nat.clog 2 1)
                                                          have q822 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q821 + 1)))
                                                          have q830 := fun (q823 : Key q3.A E.w E.b) => have q828 := (fun (q824 : q3.A) => have q825 := (@Oom.ite_up (q3.cost q824 = 0) (instDecidableEqRat (q3.cost q824) 0)
                                                            ((q823.width q824).val) 0 :); have q826 := (Nat.le_trans (Nat.le_of_lt (@Oom.fin_lt q5 (q823.width q824))) (Nat.le_refl q5) :); (Nat.le_trans q825 (Oom.Push.maxi _ _ _ _ q826
                                                            (Nat.le_refl 0)) :) :); have q829 := (Oom.Push.mul _ _ _ _ (Nat.le_refl q7) (peak_le q828) :); (Nat.le_trans (@Oom.sum_bound _ _ _) q829 :)
                                                          have q831 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q830))
                                                          let q832 := Nat.clog 2 (max q5 0)
                                                          have q833 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q477 + q832))
                                                          have q834 := Oom.C.num _ _ (@Eq.refl ℕ 0) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                          have q835 := Oom.fuse_cancel _ _ _ _ _ _ q188 (Oom.L (Nat.clog 2 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q836 := Oom.fuse_both _ _ _ _ _ _ q835 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q837 := Oom.fuse_neg _ _ _ _ _ _ q836 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q193
                                                          have q838 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _
                                                            (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q834)) q837
                                                          have q839 := Oom.fuse_cancel _ _ _ _ _ _ q196 (Oom.L (Nat.clog 2 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q840 := Oom.fuse_both _ _ _ _ _ _ q839 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
                                                          have q841 := Oom.fuse_pos _ _ _ _ _ _ q840 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q248 (Oom.FM.Forward.toHolds _ _ q838)
                                                          have q842 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L (Nat.clog 2 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q843 := Oom.L (max q147 (Nat.clog 2 0))
                                                          have q844 := Oom.fuse_cancel _ _ _ _ _ _ q842 q843 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q845 := Oom.fuse_both _ _ _ _ _ _ q844 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q846 := Oom.fuse_neg _ _ _ _ _ _ q845 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q841
                                                          have q847 := Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ (max q147 (Nat.clog 2 0)))
                                                          have q848 := Oom.fuse_cancel _ _ _ _ _ _ q239 q843 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q849 := Oom.fuse_both _ _ _ _ _ _ q848 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q850 := Oom.fuse_neg _ _ _ _ _ _ q849 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q259
                                                          have q851 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q843 q255))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                            (Int.negSucc 0) q843 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 0)) Oom.dotZ)))) _ q847 q850 q846
                                                          have q852 := Oom.fuse_cancel _ _ _ _ _ _ q121 q843 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q853 := Oom.fuse_both _ _ _ _ _ _ q852 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q854 := Oom.fuse_pos _ _ _ _ _ _ q853 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q851)
                                                          have q855 := Oom.fuse_left _ _ _ _ _ _ q117 q843 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q856 := Oom.L q832
                                                          have q857 := Oom.fuse_cancel _ _ _ _ _ _ q855 q856 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q858 := Oom.fuse_both _ _ _ _ _ _ q857 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q859 := Oom.fuse_neg _ _ _ _ _ _ q858 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q854
                                                          have q860 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q856 (Oom.dot (Int.ofNat 1) q843 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q832 _
                                                            (@Oom.eq_le q832 _ (@Oom.C.maxi q5 _))) q859
                                                          have q861 := Oom.fuse_cancel _ _ _ _ _ _ q121 q856 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q862 := Oom.fuse_both _ _ _ _ _ _ q861 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q863 := Oom.fuse_pos _ _ _ _ _ _ q862 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q860)
                                                          have q864 := Oom.fuse_left _ _ _ _ _ _ q117 q856 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q865 := Oom.L (q477 + q832)
                                                          have q866 := Oom.fuse_cancel _ _ _ _ _ _ q864 q865 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q867 := Oom.fuse_both _ _ _ _ _ _ q866 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q868 := Oom.fuse_neg _ _ _ _ _ _ q867 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q863
                                                          have q869 := Oom.fuse_cancel _ _ _ _ _ _ q487 q865 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q870 := Oom.fuse_both _ _ _ _ _ _ q869 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q871 := Oom.fuse_neg _ _ _ _ _ _ q870 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q486
                                                          have q872 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q865 q492))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                            (Int.negSucc 0) q865 (Oom.dot (Int.ofNat 1) q856 Oom.dotZ)))) _ (And.left q833) q871 q868
                                                          have q873 := Oom.fuse_cancel _ _ _ _ _ _ q121 q865 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q874 := Oom.fuse_both _ _ _ _ _ _ q873 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q875 := Oom.fuse_pos _ _ _ _ _ _ q874 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q872)
                                                          have q876 := Oom.fuse_left _ _ _ _ _ _ q117 q865 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q877 := Oom.L (Nat.clog 2 (q7 * max q5 0))
                                                          have q878 := Oom.fuse_cancel _ _ _ _ _ _ q876 q877 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q879 := Oom.fuse_both _ _ _ _ _ _ q878 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q880 := Oom.fuse_neg _ _ _ _ _ _ q879 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q875
                                                          have q881 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q877 (Oom.dot (Int.ofNat 1) q865 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.C.mul q7 _)) q880
                                                          have q882 := Oom.fuse_cancel _ _ _ _ _ _ q121 q877 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q883 := Oom.fuse_both _ _ _ _ _ _ q882 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q884 := Oom.fuse_pos _ _ _ _ _ _ q883 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q881)
                                                          have q885 := Oom.fuse_left _ _ _ _ _ _ q117 q877 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q886 := Oom.L q820
                                                          have q887 := Oom.fuse_cancel _ _ _ _ _ _ q885 q886 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q888 := Oom.fuse_both _ _ _ _ _ _ q887 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q889 := Oom.fuse_neg _ _ _ _ _ _ q888 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q884
                                                          have q890 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q886 (Oom.dot (Int.ofNat 1) q877 Oom.dotZ)))) _ q831 q889
                                                          have q891 := Oom.fuse_cancel _ _ _ _ _ _ q121 q886 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q892 := Oom.fuse_both _ _ _ _ _ _ q891 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q893 := Oom.fuse_pos _ _ _ _ _ _ q892 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q890)
                                                          have q894 := Oom.fuse_left _ _ _ _ _ _ q117 q886 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q895 := Oom.L q821
                                                          have q896 := Oom.fuse_cancel _ _ _ _ _ _ q894 q895 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q897 := Oom.fuse_both _ _ _ _ _ _ q896 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q898 := Oom.fuse_neg _ _ _ _ _ _ q897 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q893
                                                          have q899 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q895 (Oom.dot (Int.ofNat 1) q886 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q895 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q821)) q898
                                                            (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q200 q895 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1)))
                                                            (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q525)
                                                          have q900 := Oom.fuse_cancel _ _ _ _ _ _ q121 q895 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q901 := Oom.fuse_both _ _ _ _ _ _ q900 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                                          have q902 := Oom.fuse_pos _ _ _ _ _ _ q901 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q899)
                                                          have q903 := Oom.fuse_left _ _ _ _ _ _ q117 q895 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q904 := Oom.L (q821 + 1)
                                                          have q905 := Oom.fuse_cancel _ _ _ _ _ _ q903 q904 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q906 := Oom.fuse_both _ _ _ _ _ _ q905 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q907 := Oom.fuse_neg _ _ _ _ _ _ q906 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q902
                                                          have q908 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q904 (Oom.dot (Int.ofNat 1) q895 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q904 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q822 q907 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                                                            (@Oom.fuse_cancel _ _ _ _ _ _ q223 q904 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                            (@Eq.refl Bool true) _ _ q541)
                                                          have q909 := Oom.fuse_cancel _ _ _ _ _ _ q121 q904 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q910 := Oom.fuse_both _ _ _ _ _ _ q909 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                          have q911 := Oom.fuse_pos _ _ _ _ _ _ q910 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q908)
                                                          have q912 := Oom.fuse_left _ _ _ _ _ _ q117 q904 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q913 := Oom.L (Nat.clog 2 (q819 + 1))
                                                          have q914 := Oom.fuse_cancel _ _ _ _ _ _ q912 q913 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q915 := Oom.fuse_both _ _ _ _ _ _ q914 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q916 := Oom.fuse_neg _ _ _ _ _ _ q915 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q911
                                                          have q917 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q913 (Oom.dot (Int.ofNat 1) q904 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.C.add _ _)) q916
                                                          have q918 := Oom.fuse_cancel _ _ _ _ _ _ q121 q913 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q919 := Oom.fuse_both _ _ _ _ _ _ q918 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                          have q920 := Oom.fuse_pos _ _ _ _ _ _ q919 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q917)
                                                          have q921 := Oom.fuse_left _ _ _ _ _ _ q117 q913 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q922 := Oom.fuse_cancel _ _ _ _ _ _ q921 q815 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q923 := Oom.fuse_both _ _ _ _ _ _ q922 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q924 := Oom.fuse_neg _ _ _ _ _ _ q923 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q920
                                                          have q925 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q815 (Oom.dot (Int.ofNat 1) q913 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q23 _
                                                            (@Oom.eq_le q23 _ rfl)) q924
                                                          have q926 := Oom.fuse_cancel _ _ _ _ _ _ q293 q815 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q927 := Oom.fuse_both _ _ _ _ _ _ q926 Oom.dotU (Int.negSucc 6) (Int.ofNat 3) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                          have q928 := Oom.fuse_pos _ _ _ _ _ _ q927 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q298 (Oom.FM.Forward.toHolds _ _ q925)
                                                          have q929 := Oom.fuse_left _ _ _ _ _ _ q160 q815 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q930 := Oom.fuse_cancel _ _ _ _ _ _ q929 q810 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q931 := Oom.fuse_both _ _ _ _ _ _ q930 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q932 := Oom.fuse_neg _ _ _ _ _ _ q931 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q928
                                                          have q933 := Oom.FM.Forward.lift2 _ _ _ q818 q932 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q117 q810 _ _ (@Eq.refl ℤ
                                                            (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q571)
                                                          have q934 := Oom.fuse_cancel _ _ _ _ _ _ q576 q810 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q935 := Oom.fuse_both _ _ _ _ _ _ q934 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q936 := Oom.fuse_pos _ _ _ _ _ _ q935 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q459 (Oom.FM.Forward.toHolds _ _ q933)
                                                          have q937 := Oom.fuse_left _ _ _ _ _ _ q438 q810 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q938 := Oom.fuse_cancel _ _ _ _ _ _ q937 q809 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q939 := Oom.fuse_both _ _ _ _ _ _ q938 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q940 := Oom.fuse_neg _ _ _ _ _ _ q939 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q936
                                                          have q941 := Oom.FM.Forward.lift2 _ _ _ q813 q940 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q616 _ q377 q809 _ _ (@Eq.refl ℤ
                                                            (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q383)
                                                          have q942 := Oom.fuse_cancel _ _ _ _ _ _ q386 q809 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q943 := Oom.fuse_both _ _ _ _ _ _ q942 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                                                          have q944 := Oom.fuse_pos _ _ _ _ _ _ q943 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q941)
                                                          have q945 := Oom.fuse_left _ _ _ _ _ _ q96 q809 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q946 := Oom.L q26
                                                          have q947 := Oom.fuse_cancel _ _ _ _ _ _ q945 q946 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q948 := Oom.fuse_both _ _ _ _ _ _ q947 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q949 := Oom.fuse_neg _ _ _ _ _ _ q948 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q944
                                                          let q950 := peak fun i => if q3.cost i = 0 then 0 + 0 + 0 else 0
                                                          have q951 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q7 * q950))
                                                          have q955 := fun (q952 : q3.A) => have q953 := (@Oom.ite_up (q3.cost q952 = 0) (instDecidableEqRat (q3.cost q952) 0) (0 + 0 + 0) 0 :); (Nat.le_trans q953 (Nat.le_refl (max
                                                            (0 + 0 + 0) 0)) :)
                                                          have q956 := Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ (max (0 + 0 + 0) 0))
                                                          have q957 := Oom.fuse_cancel _ _ _ _ _ _ q356 (Oom.L (max (0 + 0 + 0) 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q958 := Oom.fuse_both _ _ _ _ _ _ q957 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q959 := Oom.fuse_neg _ _ _ _ _ _ q958 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q355
                                                          have q960 := Oom.fuse_cancel _ _ _ _ _ _ q188 (Oom.L (max (0 + 0 + 0) 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q961 := Oom.fuse_both _ _ _ _ _ _ q960 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q962 := Oom.fuse_neg _ _ _ _ _ _ q961 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q193
                                                          have q963 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max (0 + 0 + 0) 0)) (Oom.dot (Int.ofNat 1) (Oom.L
                                                            (0 + 0 + 0)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max (0 + 0 + 0) 0)) (Oom.dot (Int.ofNat 1)
                                                            (Oom.L 0) Oom.dotZ)))) _ q956 q959 q962
                                                          have q964 := Oom.fuse_cancel _ _ _ _ _ _ q52 (Oom.L (max (0 + 0 + 0) 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q965 := Oom.fuse_both _ _ _ _ _ _ q964 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q966 := Oom.fuse_pos _ _ _ _ _ _ q965 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q963)
                                                          have q967 := Oom.fuse_left _ _ _ _ _ _ q42 (Oom.L (max (0 + 0 + 0) 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q968 := Oom.fuse_cancel _ _ _ _ _ _ q967 (Oom.L q950) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q969 := Oom.fuse_both _ _ _ _ _ _ q968 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q970 := Oom.fuse_neg _ _ _ _ _ _ q969 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q966
                                                          have q971 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q950) (Oom.dot (Int.ofNat 1) (Oom.L (max
                                                            (0 + 0 + 0) 0)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q955)) q970
                                                          have q972 := Oom.fuse_cancel _ _ _ _ _ _ q52 (Oom.L q950) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q973 := Oom.fuse_both _ _ _ _ _ _ q972 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q974 := Oom.fuse_pos _ _ _ _ _ _ q973 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                            (Oom.FM.Forward.toHolds _ _ q971)
                                                          let q975 := Oom.L (q7 * q950)
                                                          let q976 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q975 Oom.dotZ)
                                                          have q977 := Oom.FM.Forward.constImp (Oom.Miss false q976) _ q974
                                                          have q978 := Oom.FM.Forward.lift2 (Oom.Miss false q976) _ _ (And.right (And.right q951)) (@Oom.FM.Forward.trivialImp _) q977
                                                          have q979 := Oom.fuse_cancel _ _ _ _ _ _ q52 q975 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q980 := Oom.fuse_both _ _ _ _ _ _ q979 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                          have q981 := Oom.fuse_pos _ _ _ _ _ _ q980 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q978)
                                                          have q982 := Oom.fuse_left _ _ _ _ _ _ q42 q975 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q983 := Oom.fuse_cancel _ _ _ _ _ _ q982 (Oom.L q22) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q984 := Oom.fuse_both _ _ _ _ _ _ q983 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                          have q985 := Oom.fuse_neg _ _ _ _ _ _ q984 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q981
                                                          have q986 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q22) (Oom.dot (Int.ofNat 1) q975 Oom.dotZ)))) _
                                                            (@Oom.Laws.L_leRow q22 _ (@Oom.sum_bound _ _ _)) q985
                                                          have q987 := Oom.fuse_cancel _ _ _ _ _ _ q52 (Oom.L q22) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q988 := Oom.fuse_both _ _ _ _ _ _ q987 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q989 := Oom.fuse_pos _ _ _ _ _ _ q988 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                            (Oom.FM.Forward.toHolds _ _ q986)
                                                          have q990 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q946 q616))) _ q989
                                                          have q991 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q946 (Oom.dot (Int.ofNat 1) q809 Oom.dotZ)))) _ _
                                                            (And.right q807) q949 q990
                                                          have q992 := Oom.fuse_cancel _ _ _ _ _ _ q386 q946 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q993 := Oom.fuse_both _ _ _ _ _ _ q992 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                                                          have q994 := Oom.fuse_pos _ _ _ _ _ _ q993 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q991)
                                                          have q995 := Oom.fuse_left _ _ _ _ _ _ q96 q946 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q996 := Oom.L q27
                                                          have q997 := Oom.fuse_cancel _ _ _ _ _ _ q995 q996 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q998 := Oom.fuse_both _ _ _ _ _ _ q997 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q999 := Oom.fuse_neg _ _ _ _ _ _ q998 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q994
                                                          have q1000 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q996 (Oom.dot (Int.ofNat 1) q946 Oom.dotZ)))) _ _ (And.left q806) q999
                                                            (@Oom.FM.Forward.constImp _ _ q339)
                                                          have q1001 := Oom.fuse_cancel _ _ _ _ _ _ q386 q996 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1002 := Oom.fuse_both _ _ _ _ _ _ q1001 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                                                          have q1003 := Oom.fuse_pos _ _ _ _ _ _ q1002 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1000)
                                                          have q1004 := Oom.fuse_left _ _ _ _ _ _ q96 q996 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q1005 := Oom.L q31
                                                          have q1006 := Oom.fuse_cancel _ _ _ _ _ _ q1004 q1005 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1007 := Oom.fuse_both _ _ _ _ _ _ q1006 Oom.dotU (Int.ofNat 1) (Int.ofNat 8) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q1008 := Oom.fuse_neg _ _ _ _ _ _ q1007 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1003
                                                          have q1009 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q30))
                                                          let q1011 := Oom.L q29
                                                          let q1012 := Oom.L q28
                                                          have q1015 := fun (q1010 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1011 (Oom.dot (Int.ofNat 1) q1012 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))))
                                                            (q1013 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1011 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q29))
                                                            (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1011 _ _ _ (@Oom.Order.step _ _ _ q1012 _ _ rfl) rfl) q1010) q1013
                                                          have q1016 := Oom.fuse_left _ _ _ _ _ _ q117 q815 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1017 := Oom.fuse_cancel _ _ _ _ _ _ q1016 q1012 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1018 := Oom.fuse_both _ _ _ _ _ _ q1017 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q1019 := Oom.fuse_cancel _ _ _ _ _ _ q121 q815 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1020 := Oom.fuse_both _ _ _ _ _ _ q1019 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
                                                          have q1021 := Oom.fuse_pos _ _ _ _ _ _ q1020 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q925)
                                                          have q1022 := Oom.fuse_neg _ _ _ _ _ _ q1018 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1021
                                                          have q1023 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                                          have q1024 := Oom.fuse_cancel _ _ _ _ _ _ q1023 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          let q1025 := Oom.L (span fun (s : Key q3.A E.w E.b) => E.r.mark)
                                                          have q1026 := Oom.fuse_cancel _ _ _ _ _ _ q1024 q1025 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1027 := Oom.fuse_both _ _ _ _ _ _ q1026 Oom.dotU (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          let q1028 := peak fun (s : Key q3.A E.w E.b) => E.r.mark
                                                          let q1029 := max (Nat.clog 2 q1028) (Nat.clog 2 1)
                                                          have q1030 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1029 + 1)))
                                                          have q1032 := fun (q1031 : Key q3.A E.w E.b) => Nat.le_refl E.r.mark
                                                          have q1033 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q1032))
                                                          have q1034 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (mark E))
                                                          have q1035 := Oom.fuse_cancel _ _ _ _ _ _ q178 (Oom.L (Nat.clog 2 E.r.mark)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1036 := Oom.fuse_both _ _ _ _ _ _ q1035 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1037 := Oom.fuse_neg _ _ _ _ _ _ q1036 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q177
                                                          have q1038 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 E.r.mark)) q204))) _ q1034 q1037
                                                          have q1039 := Oom.fuse_cancel _ _ _ _ _ _ q121 (Oom.L (Nat.clog 2 E.r.mark)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1040 := Oom.fuse_both _ _ _ _ _ _ q1039 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1041 := Oom.fuse_pos _ _ _ _ _ _ q1040 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1038)
                                                          have q1042 := Oom.fuse_left _ _ _ _ _ _ q117 (Oom.L (Nat.clog 2 E.r.mark)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q1043 := Oom.L (Nat.clog 2 q1028)
                                                          have q1044 := Oom.fuse_cancel _ _ _ _ _ _ q1042 q1043 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1045 := Oom.fuse_both _ _ _ _ _ _ q1044 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1046 := Oom.fuse_neg _ _ _ _ _ _ q1045 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1041
                                                          have q1047 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1043 (Oom.dot (Int.ofNat 1) (Oom.L
                                                            (Nat.clog 2 E.r.mark)) Oom.dotZ)))) _ q1033 q1046
                                                          have q1048 := Oom.fuse_cancel _ _ _ _ _ _ q121 q1043 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1049 := Oom.fuse_both _ _ _ _ _ _ q1048 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1050 := Oom.fuse_pos _ _ _ _ _ _ q1049 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1047)
                                                          have q1051 := Oom.fuse_left _ _ _ _ _ _ q117 q1043 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q1052 := Oom.L q1029
                                                          have q1053 := Oom.fuse_cancel _ _ _ _ _ _ q1051 q1052 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1054 := Oom.fuse_both _ _ _ _ _ _ q1053 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1055 := Oom.fuse_neg _ _ _ _ _ _ q1054 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1050
                                                          have q1056 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1052 (Oom.dot (Int.ofNat 1) q1043 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1052 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (@Oom.Laws.L_max_up _ _ q1029 rfl) q1055
                                                            (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q200 q1052 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
                                                            (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q199)
                                                          have q1057 := Oom.fuse_cancel _ _ _ _ _ _ q121 q1052 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1058 := Oom.fuse_both _ _ _ _ _ _ q1057 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1059 := Oom.fuse_pos _ _ _ _ _ _ q1058 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1056)
                                                          have q1060 := Oom.fuse_left _ _ _ _ _ _ q117 q1052 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q1061 := Oom.L (q1029 + 1)
                                                          have q1062 := Oom.fuse_cancel _ _ _ _ _ _ q1060 q1061 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1063 := Oom.fuse_both _ _ _ _ _ _ q1062 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1064 := Oom.fuse_neg _ _ _ _ _ _ q1063 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1059
                                                          have q1065 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1061 (Oom.dot (Int.ofNat 1) q1052 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1061 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q1030 q1064 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                                                            (@Oom.fuse_cancel _ _ _ _ _ _ q223 q1061 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                            (@Eq.refl Bool true) _ _ q222)
                                                          have q1066 := Oom.fuse_cancel _ _ _ _ _ _ q121 q1061 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1067 := Oom.fuse_both _ _ _ _ _ _ q1066 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q1068 := Oom.fuse_pos _ _ _ _ _ _ q1067 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1065)
                                                          have q1069 := Oom.fuse_left _ _ _ _ _ _ q117 q1061 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q1070 := Oom.L (Nat.clog 2 (q1028 + 1))
                                                          have q1071 := Oom.fuse_cancel _ _ _ _ _ _ q1069 q1070 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1072 := Oom.fuse_both _ _ _ _ _ _ q1071 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1073 := Oom.fuse_neg _ _ _ _ _ _ q1072 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1068
                                                          have q1074 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1070 (Oom.dot (Int.ofNat 1) q1061 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.C.add _ _)) q1073
                                                          have q1075 := Oom.fuse_cancel _ _ _ _ _ _ q121 q1070 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1076 := Oom.fuse_both _ _ _ _ _ _ q1075 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q1077 := Oom.fuse_pos _ _ _ _ _ _ q1076 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1074)
                                                          have q1078 := Oom.fuse_left _ _ _ _ _ _ q117 q1070 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1079 := Oom.fuse_cancel _ _ _ _ _ _ q1078 q1025 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1080 := Oom.fuse_both _ _ _ _ _ _ q1079 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1081 := Oom.fuse_neg _ _ _ _ _ _ q1080 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1077
                                                          have q1082 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1025 (Oom.dot (Int.ofNat 1) q1070 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                            (@Oom.eq_le _ _ rfl)) q1081
                                                          have q1083 := Oom.fuse_pos _ _ _ _ _ _ q1027 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1082)
                                                          have q1084 := Oom.fuse_left _ _ _ _ _ _ q117 q1025 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1085 := Oom.fuse_cancel _ _ _ _ _ _ q1084 q1012 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1086 := Oom.fuse_both _ _ _ _ _ _ q1085 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q1087 := Oom.fuse_neg _ _ _ _ _ _ q1086 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1083
                                                          have q1088 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1012 (Oom.dot (Int.ofNat 1) q815 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1012 (Oom.dot (Int.ofNat 1) q1025 Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q28)) q1022 q1087
                                                          have q1089 := Oom.fuse_cancel _ _ _ _ _ _ q293 q1012 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1090 := Oom.fuse_both _ _ _ _ _ _ q1089 Oom.dotU (Int.negSucc 6) (Int.ofNat 3) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                          have q1091 := Oom.fuse_pos _ _ _ _ _ _ q1090 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q298 (Oom.FM.Forward.toHolds _ _ q1088)
                                                          have q1092 := Oom.fuse_left _ _ _ _ _ _ q160 q1012 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1093 := Oom.fuse_cancel _ _ _ _ _ _ q1092 q1011 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1094 := Oom.fuse_both _ _ _ _ _ _ q1093 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q1095 := Oom.fuse_neg _ _ _ _ _ _ q1094 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1091
                                                          have q1096 := Oom.FM.Forward.lift2 _ _ _ q1015 q1095 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q117 q1011 _ _ (@Eq.refl ℤ
                                                            (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q571)
                                                          have q1097 := Oom.fuse_cancel _ _ _ _ _ _ q121 q1011 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1098 := Oom.fuse_both _ _ _ _ _ _ q1097 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                                                          have q1099 := Oom.fuse_pos _ _ _ _ _ _ q1098 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1096)
                                                          have q1100 := Oom.fuse_left _ _ _ _ _ _ q117 q1011 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          let q1101 := Oom.L q30
                                                          have q1102 := Oom.fuse_cancel _ _ _ _ _ _ q1100 q1101 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1103 := Oom.fuse_both _ _ _ _ _ _ q1102 Oom.dotU (Int.ofNat 1) (Int.ofNat 8) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q1104 := Oom.fuse_neg _ _ _ _ _ _ q1103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1099
                                                          have q1105 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1101 (Oom.dot (Int.ofNat 1) q1011 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1101 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q1009 q1104 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                                                            (@Oom.fuse_cancel _ _ _ _ _ _ q223 q1101 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 6))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                            (@Eq.refl Bool true) _ _ q778)
                                                          have q1106 := Oom.fuse_cancel _ _ _ _ _ _ q113 q1101 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1107 := Oom.fuse_both _ _ _ _ _ _ q1106 Oom.dotU (Int.negSucc 6) (Int.ofNat 8) (Int.ofNat 1) rfl
                                                          have q1108 := Oom.fuse_pos _ _ _ _ _ _ q1107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q639 (Oom.FM.Forward.toHolds _ _ q1105)
                                                          have q1109 := Oom.fuse_left _ _ _ _ _ _ q96 q1101 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1110 := Oom.fuse_cancel _ _ _ _ _ _ q1109 q1005 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1111 := Oom.fuse_both _ _ _ _ _ _ q1110 Oom.dotU (Int.ofNat 1) (Int.ofNat 8) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                                          have q1112 := Oom.fuse_neg _ _ _ _ _ _ q1111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1108
                                                          have q1113 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1005 (Oom.dot (Int.ofNat 1) q996 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1005 (Oom.dot (Int.ofNat 1) q1101 Oom.dotZ)))) _ q805 q1008 q1112
                                                          have q1114 := Oom.fuse_cancel _ _ _ _ _ _ q59 q1005 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1115 := Oom.fuse_both _ _ _ _ _ _ q1114 Oom.dotU (Int.negSucc 0) (Int.ofNat 8) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                                          have q1116 := Oom.fuse_pos _ _ _ _ _ _ q1115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q804 (Oom.FM.Forward.toHolds _ _ q1113)
                                                          let q1117 := Oom.L q35
                                                          have q1118 := Oom.fuse_left _ _ _ _ _ _ q46 q1005 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1119 := Oom.fuse_cancel _ _ _ _ _ _ q1118 q1117 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1120 := Oom.fuse_both _ _ _ _ _ _ q1119 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1121 := Oom.fuse_neg _ _ _ _ _ _ q1120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1116
                                                          have q1122 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q34))
                                                          have q1123 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q33))
                                                          let q1125 := Oom.L q32
                                                          let q1126 := Oom.L (Y E ^ 12)
                                                          have q1129 := fun (q1124 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1125 (Oom.dot (Int.ofNat 1) q1126 (Oom.dot (Int.ofNat 1) q45 Oom.dotZ)))))
                                                            (q1127 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1125 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q32))
                                                            (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1125 _ _ _ (@Oom.Order.step _ _ q45 q1126 _ _ rfl) rfl) q1124) q1127
                                                          have q1130 := Oom.fuse_cancel _ _ _ _ _ _ q44 q45 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1131 := Oom.fuse_left _ _ _ _ _ _ q1130 q1126 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1132 := Oom.fuse_cancel _ _ _ _ _ _ q1131 q1125 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1133 := Oom.fuse_both _ _ _ _ _ _ q1132 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1134 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (Y E ^ 12 :)) _ (@Eq.refl ℕ 12) (@Eq.refl Bool true)
                                                          have q1135 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 12) (Int.ofNat 6001)
                                                          have q1136 := Oom.fuse_cancel _ _ _ _ _ _ q1135 q43 (Int.negSucc 11) (Int.ofNat 1) rfl
                                                          have q1137 := Oom.fuse_both _ _ _ _ _ _ q1136 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                          have q1138 := Oom.fuse_pos _ _ _ _ _ _ q1137 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q86
                                                          have q1139 := Oom.fuse_cancel _ _ _ _ _ _ q44 q1126 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1140 := Oom.fuse_both _ _ _ _ _ _ q1139 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q1141 := Oom.fuse_neg _ _ _ _ _ _ q1140 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1138
                                                          have q1142 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1126 (Oom.dot (Int.ofNat 12) q43 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1126 Oom.dotZ))) _ q1134 (@Oom.FM.Forward.trivialImp _) q1141
                                                          have q1143 := Oom.fuse_cancel _ _ _ _ _ _ q53 q1126 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1144 := Oom.fuse_both _ _ _ _ _ _ q1143 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1145 := Oom.fuse_pos _ _ _ _ _ _ q1144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1142)
                                                          have q1146 := Oom.fuse_neg _ _ _ _ _ _ q1133 rfl rfl rfl false false q1145
                                                          have q1147 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 13) (Int.ofNat 6501)
                                                          have q1148 := Oom.fuse_cancel _ _ _ _ _ _ q1147 q43 (Int.negSucc 12) (Int.ofNat 1) rfl
                                                          have q1149 := Oom.fuse_both _ _ _ _ _ _ q1148 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                          have q1150 := Oom.fuse_pos _ _ _ _ _ _ q1149 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q86
                                                          have q1151 := Oom.fuse_both _ _ _ _ _ _ q52 q43 (Int.negSucc 11) (Int.negSucc 0) (Int.negSucc 12) rfl
                                                          have q1152 := Oom.fuse_cancel _ _ _ _ _ _ q1151 q45 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q1153 := Oom.fuse_both _ _ _ _ _ _ q1152 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q1154 := Oom.fuse_pos _ _ _ _ _ _ q1153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1150 (Oom.FM.Forward.toHolds _ _ q90)
                                                          have q1155 := Oom.fuse_cancel _ _ _ _ _ _ q46 q1125 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1156 := Oom.fuse_both _ _ _ _ _ _ q1155 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1157 := Oom.fuse_neg _ _ _ _ _ _ q1156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1154
                                                          have q1158 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1129 q1146 q1157)
                                                          have q1159 := Oom.fuse_cancel _ _ _ _ _ _ q54 q1125 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1160 := Oom.fuse_both _ _ _ _ _ _ q1159 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1161 := Oom.fuse_pos _ _ _ _ _ _ q1160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1158
                                                          let q1162 := Oom.L q33
                                                          have q1163 := Oom.fuse_left _ _ _ _ _ _ q46 q1125 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1164 := Oom.fuse_cancel _ _ _ _ _ _ q1163 q1162 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1165 := Oom.fuse_both _ _ _ _ _ _ q1164 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1166 := Oom.fuse_neg _ _ _ _ _ _ q1165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1161
                                                          let q1167 := Oom.dot (Int.ofNat 1) q1125 Oom.dotZ
                                                          have q1168 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1162 q1167))) _ _ (And.right q1123) q1166
                                                            (@Oom.FM.Forward.constImp _ _ q339)
                                                          have q1169 := Oom.fuse_cancel _ _ _ _ _ _ q54 q1162 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1170 := Oom.fuse_both _ _ _ _ _ _ q1169 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1171 := Oom.fuse_pos _ _ _ _ _ _ q1170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1168)
                                                          let q1172 := Oom.L q34
                                                          have q1173 := Oom.fuse_left _ _ _ _ _ _ q46 q1162 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1174 := Oom.fuse_cancel _ _ _ _ _ _ q1173 q1172 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1175 := Oom.fuse_both _ _ _ _ _ _ q1174 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1176 := Oom.fuse_neg _ _ _ _ _ _ q1175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1171
                                                          have q1177 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1172 (Oom.dot (Int.ofNat 1) q1162 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1172 q1167))) _ q1122 q1176 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                                                            (@Oom.fuse_cancel _ _ _ q1167 _ _ q1163 q1172 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                            (@Eq.refl Bool true) _ _ q1161)
                                                          have q1178 := Oom.fuse_cancel _ _ _ _ _ _ q54 q1172 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1179 := Oom.fuse_both _ _ _ _ _ _ q1178 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1180 := Oom.fuse_pos _ _ _ _ _ _ q1179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1177)
                                                          have q1181 := Oom.fuse_left _ _ _ _ _ _ q46 q1172 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1182 := Oom.fuse_cancel _ _ _ _ _ _ q1181 q1117 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1183 := Oom.fuse_both _ _ _ _ _ _ q1182 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                          have q1184 := Oom.fuse_neg _ _ _ _ _ _ q1183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1180
                                                          have q1185 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1117 (Oom.dot (Int.ofNat 1) q1005 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1117 (Oom.dot (Int.ofNat 1) q1172 Oom.dotZ)))) _ q798 q1121 q1184
                                                          have q1186 := Oom.fuse_cancel _ _ _ _ _ _ q54 q1117 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1187 := Oom.fuse_both _ _ _ _ _ _ q1186 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1188 := Oom.fuse_pos _ _ _ _ _ _ q1187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1185)
                                                          let q1189 := Oom.L q36
                                                          have q1190 := Oom.fuse_left _ _ _ _ _ _ q46 q1117 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1191 := Oom.fuse_cancel _ _ _ _ _ _ q1190 q1189 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1192 := Oom.fuse_both _ _ _ _ _ _ q1191 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q1193 := Oom.fuse_neg _ _ _ _ _ _ q1192 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1188
                                                          have q1194 := Oom.fuse_left _ _ _ _ _ _ q52 q43 (Int.negSucc 11) (Int.negSucc 11) rfl
                                                          have q1195 := Oom.fuse_left _ _ _ _ _ _ q1194 q45 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1196 := Oom.fuse_cancel _ _ _ _ _ _ q1195 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1197 := Oom.fuse_both _ _ _ _ _ _ q1196 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q1198 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 13) (Int.ofNat 6502)
                                                          have q1199 := Oom.fuse_cancel _ _ _ _ _ _ q1198 q43 (Int.negSucc 12) (Int.ofNat 1) rfl
                                                          have q1200 := Oom.fuse_both _ _ _ _ _ _ q1199 Oom.dotU (Int.negSucc 1) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                          have q1201 := Oom.fuse_pos _ _ _ _ _ _ q1200 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q86
                                                          have q1202 := Oom.fuse_both _ _ _ _ _ _ q1152 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                                                          have q1203 := Oom.fuse_pos _ _ _ _ _ _ q1202 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1201 (Oom.FM.Forward.toHolds _ _ q90)
                                                          have q1204 := Oom.fuse_pos _ _ _ _ _ _ q1197 rfl rfl rfl true _ q1203 q221
                                                          have q1205 := Oom.fuse_left _ _ _ _ _ _ q46 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1206 := Oom.fuse_cancel _ _ _ _ _ _ q1205 q1189 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1207 := Oom.fuse_both _ _ _ _ _ _ q1206 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                          have q1208 := Oom.fuse_neg _ _ _ _ _ _ q1207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1204
                                                          have q1209 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1189 (Oom.dot (Int.ofNat 1) q1117 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1189 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q797 q1193 q1208
                                                          have q1210 := Oom.fuse_cancel _ _ _ _ _ _ q54 q1189 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1211 := Oom.fuse_both _ _ _ _ _ _ q1210 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1212 := Oom.fuse_pos _ _ _ _ _ _ q1211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1209)
                                                          have q1213 := Oom.fuse_left _ _ _ _ _ _ q46 q1189 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1214 := Oom.fuse_cancel _ _ _ _ _ _ q1213 q792 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1215 := Oom.fuse_both _ _ _ _ _ _ q1214 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                          have q1216 := Oom.fuse_neg _ _ _ _ _ _ q1215 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1212
                                                          have q1217 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q792 (Oom.dot (Int.ofNat 1) q632 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q792 (Oom.dot (Int.ofNat 1) q1189 Oom.dotZ)))) _ q422 q796 q1216
                                                          have q1218 := Oom.fuse_cancel _ _ _ _ _ _ q54 q792 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1219 := Oom.fuse_both _ _ _ _ _ _ q1218 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1220 := Oom.fuse_pos _ _ _ _ _ _ q1219 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1217)
                                                          let q1221 := Oom.L q38
                                                          have q1222 := Oom.fuse_left _ _ _ _ _ _ q46 q792 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1223 := Oom.fuse_cancel _ _ _ _ _ _ q1222 q1221 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1224 := Oom.fuse_both _ _ _ _ _ _ q1223 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                          have q1225 := Oom.fuse_neg _ _ _ _ _ _ q1224 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1220
                                                          have q1226 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 13) (Int.ofNat 6504)
                                                          have q1227 := Oom.fuse_cancel _ _ _ _ _ _ q1226 q43 (Int.negSucc 12) (Int.ofNat 1) rfl
                                                          have q1228 := Oom.fuse_both _ _ _ _ _ _ q1227 Oom.dotU (Int.negSucc 3) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                          have q1229 := Oom.fuse_pos _ _ _ _ _ _ q1228 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q86
                                                          have q1230 := Oom.fuse_both _ _ _ _ _ _ q1152 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) rfl
                                                          have q1231 := Oom.fuse_pos _ _ _ _ _ _ q1230 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1229 (Oom.FM.Forward.toHolds _ _ q90)
                                                          have q1232 := Oom.fuse_both _ _ _ _ _ _ q1196 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) rfl
                                                          have q1233 := Oom.fuse_pos _ _ _ _ _ _ q1232 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1231 q221
                                                          have q1234 := Oom.fuse_cancel _ _ _ _ _ _ q1205 q1221 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1235 := Oom.fuse_both _ _ _ _ _ _ q1234 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                                                          have q1236 := Oom.fuse_neg _ _ _ _ _ _ q1235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1233
                                                          have q1237 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1221 (Oom.dot (Int.ofNat 1) q792 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1221 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q421 q1225 q1236
                                                          have q1238 := Oom.fuse_cancel _ _ _ _ _ _ q54 q1221 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1239 := Oom.fuse_both _ _ _ _ _ _ q1238 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1240 := Oom.fuse_pos _ _ _ _ _ _ q1239 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1237)
                                                          have q1241 := Oom.fuse_left _ _ _ _ _ _ q46 q1221 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q1242 := Oom.fuse_cancel _ _ _ _ _ _ q1241 q47 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1243 := Oom.fuse_both _ _ _ _ _ _ q1242 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                          have q1244 := Oom.fuse_neg _ _ _ _ _ _ q1243 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1240
                                                          have q1245 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q47 (Oom.dot (Int.ofNat 1) q60 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                            (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q47 (Oom.dot (Int.ofNat 1) q1221 Oom.dotZ)))) _ q57 q420 q1244
                                                          have q1246 := Oom.fuse_pos _ _ _ _ _ _ q56 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1245)
                                                          have q1247 := Oom.fuse_neg _ _ _ _ _ _ q51 rfl rfl rfl false false q1246
                                                          have q1248 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 13) (Int.ofNat 6506)
                                                          have q1249 := Oom.fuse_cancel _ _ _ _ _ _ q1248 q43 (Int.negSucc 12) (Int.ofNat 1) rfl
                                                          have q1250 := Oom.fuse_both _ _ _ _ _ _ q1249 Oom.dotU (Int.negSucc 5) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                          have q1251 := Oom.fuse_pos _ _ _ _ _ _ q1250 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q86
                                                          have q1252 := Oom.fuse_both _ _ _ _ _ _ q1152 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) rfl
                                                          have q1253 := Oom.fuse_pos _ _ _ _ _ _ q1252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1251 (Oom.FM.Forward.toHolds _ _ q90)
                                                          have q1254 := Oom.fuse_both _ _ _ _ _ _ q1196 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) rfl
                                                          have q1255 := Oom.fuse_pos _ _ _ _ _ _ q1254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1253 q221
                                                          have q1256 := Oom.fuse_cancel _ _ _ _ _ _ q1205 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1257 := Oom.fuse_both _ _ _ _ _ _ q1256 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                                          have q1258 := Oom.fuse_neg _ _ _ _ _ _ q1257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1255
                                                          have q1259 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 7)
                                                          have q1260 := Oom.fuse_both _ _ _ _ _ _ q1259 q43 (Int.ofNat 12) (Int.negSucc 39) (Int.negSucc 3) rfl
                                                          have q1261 := Oom.fuse_cancel _ _ _ _ _ _ q1260 q45 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1262 := Oom.fuse_cancel _ _ _ _ _ _ q1261 q49 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q1263 := Oom.fuse_both _ _ _ _ _ _ q1262 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                          have q1264 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1999)
                                                          have q1265 := Oom.fuse_cancel _ _ _ _ _ _ q1264 q43 (Int.negSucc 3) (Int.ofNat 1) rfl
                                                          have q1266 := Oom.fuse_both _ _ _ _ _ _ q1265 Oom.dotU (Int.ofNat 1) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                          have q1267 := Oom.fuse_pos _ _ _ _ _ _ q1266 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q86
                                                          let q1269 := Oom.L (X E * q2)
                                                          have q1272 := Oom.fuse_right _ _ _ _ _ _ q42 q43 (Int.negSucc 39) (Int.ofNat 40) rfl
                                                          have q1273 := Oom.fuse_right _ _ _ _ _ _ q1272 q45 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q1274 := Oom.fuse_left _ _ _ _ _ _ q1273 q1269 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1275 := Oom.fuse_cancel _ _ _ _ _ _ q1274 q49 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1276 := Oom.fuse_both _ _ _ _ _ _ q1275 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q1277 := Oom.fuse_cancel _ _ _ _ _ _ q52 q43 (Int.ofNat 40) (Int.negSucc 39) rfl
                                                          have q1278 := Oom.fuse_cancel _ _ _ _ _ _ q1277 q45 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q1279 := Oom.fuse_cancel _ _ _ _ _ _ q1278 q1269 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q1280 := Oom.fuse_both _ _ _ _ _ _ q1279 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1285 := fun (q1281 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1269 (Oom.dot (Int.negSucc 0) (Oom.L q2) (Oom.dot (Int.negSucc 0) q45 Oom.dotZ)))))
                                                            (q1282 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q45 Oom.dotZ))) (q1283 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                            (Int.negSucc 0) (Oom.L q2) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1269 _ _ _
                                                            (@Oom.Order.step _ _ q45 _ _ _ rfl) rfl) q1281) q1282 q1283
                                                          have q1286 := Oom.fuse_cancel _ _ _ _ _ _ q1272 q45 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1287 := Oom.fuse_left _ _ _ _ _ _ q1286 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1288 := Oom.fuse_cancel _ _ _ _ _ _ q1287 q1269 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1289 := Oom.fuse_both _ _ _ _ _ _ q1288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                          have q1290 := Oom.fuse_neg _ _ _ _ _ _ q1289 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q1277 _ _ _ (@Eq.refl ℤ
                                                            (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _
                                                            (@Oom.Laws.L_powRow_lo _ _ q2 rfl 40 rfl (@Eq.refl Bool true))))
                                                          have q1291 := Oom.fuse_right _ _ _ _ _ _ q52 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q1292 := Oom.fuse_cancel _ _ _ _ _ _ q1291 q45 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q1293 := Oom.fuse_both _ _ _ _ _ _ q1292 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q1294 := Oom.fuse_pos _ _ _ _ _ _ q185 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q86
                                                          have q1295 := Oom.fuse_pos _ _ _ _ _ _ q1293 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1294 (Oom.FM.Forward.toHolds _ _ q90)
                                                          let q1296 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1269 (Oom.dot (Int.negSucc 0) q45 (Oom.dot (Int.negSucc 39) q43 Oom.dotZ)))
                                                          have q1297 := Oom.FM.Forward.constImp (Oom.Miss false q1296) _ q1295
                                                          have q1298 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 40) (Int.ofNat 20001)
                                                          have q1299 := Oom.fuse_cancel _ _ _ _ _ _ q1298 q43 (Int.negSucc 39) (Int.ofNat 1) rfl
                                                          have q1300 := Oom.fuse_both _ _ _ _ _ _ q1299 Oom.dotU (Int.negSucc 0) (Int.negSucc 499) (Int.negSucc 0) rfl
                                                          have q1301 := Oom.fuse_pos _ _ _ _ _ _ q1300 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q86
                                                          have q1302 := Oom.fuse_right _ _ _ _ _ _ q52 q43 (Int.negSucc 39) (Int.negSucc 39) rfl
                                                          have q1303 := Oom.fuse_cancel _ _ _ _ _ _ q1302 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q1304 := Oom.fuse_both _ _ _ _ _ _ q1303 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q1305 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (@Eq.refl ℕ 40) (@Eq.refl Bool true)
                                                          have q1306 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 39) q43 Oom.dotZ))) q1305
                                                          have q1307 := Oom.fuse_pos _ _ _ _ _ _ q1304 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1301 q1306
                                                          have q1308 := Oom.FM.Forward.constImp (Oom.Miss false q1296) _ q1307
                                                          have q1309 := Oom.FM.Forward.lift3 _ _ _ _ q1285 q1290 q1297 q1308
                                                          have q1310 := Oom.fuse_pos _ _ _ _ _ _ q1280 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1309)
                                                          have q1311 := Oom.fuse_neg _ _ _ _ _ _ q1276 rfl rfl rfl true true q1310
                                                          have q1315 := fun (q1 : Nat.lt (X E * q2) q40) => have q1271 := (fun (q1268 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q49 (Oom.dot
                                                            (Int.negSucc 0) q1269 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1269 q49 _ _ rfl) q1268) :);
                                                            have q1312 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1271 q1311) :); have q1313 := (Oom.fuse_pos _ _ _ _ _ _ q1263 rfl rfl rfl false _ q1267 q1312 :);
                                                            (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q49 (Oom.dot (Int.ofNat 1) q47 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                               (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q49 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q41 q1247 q1258 q1313 :)
                                                          exact Nat.le_of_not_gt q1315)
  · intro k; simp only [valid, accept, amount, cash_le]

end Engine

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
