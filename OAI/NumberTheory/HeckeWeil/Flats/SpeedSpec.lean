-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.FeedbackSpec

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

abbrev Tip (k : ℕ) := Bool × Fin k

namespace Scale

variable (c : Scale)

/-- Page split across terminal tips. -/
abbrev Partition := c.Page ≃ Tip c.k × Fin (c.P / c.q / c.T)

def partition : c.Partition :=
  Fintype.equivOfCardEq (by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := c.P / c.q / c.T
                             let q3 := Fintype.card ((Bool × Fin c.k) × Fin q2)
                             let q4 := pageCount c
                             have q5 := Oom.eq_le _ _ (@Oom.fcard (Fin q4) (Fin.fintype q4))
                             have q6 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                             let q7 := Oom.V c.S
                             have q8 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.negSucc 3) (Int.ofNat 4) rfl
                             let q9 := Oom.V c.dp
                             have q10 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.ofNat 10020) (Int.negSucc 10019) rfl
                             let q11 := Oom.V c.dJ
                             have q12 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.negSucc 9) (Int.ofNat 10) rfl
                             let q13 := Oom.V c.dT
                             have q14 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                             let q15 := Oom.V c.h
                             have q16 := Oom.fuse_right _ _ _ _ _ _ q14 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
                             let q17 := Oom.L c.k
                             have q18 := Oom.fuse_right _ _ _ _ _ _ q16 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
                             let q19 := Oom.L (Nat.card (Fin q4))
                             have q20 := Oom.fuse_left _ _ _ _ _ _ q18 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q21 := Oom.L (Fintype.card (Fin q4))
                             have q22 := Oom.fuse_cancel _ _ _ _ _ _ q20 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q23 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q24 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                             have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q7 (Int.ofNat 4) (Int.negSucc 3) rfl
                             have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 q9 (Int.negSucc 10019) (Int.ofNat 10020) rfl
                             have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 q11 (Int.ofNat 10) (Int.negSucc 9) rfl
                             have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                             have q33 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q4))
                             have q34 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 * c.k * q2))
                             let q35 := Oom.L (2 * c.k * q2)
                             let q36 := Oom.L (2 * c.k)
                             let q37 := Oom.L q2
                             have q38 := Oom.fuse_left _ _ _ _ _ _ q16 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q39 := Oom.fuse_right _ _ _ _ _ _ q38 q17 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q40 := Oom.fuse_left _ _ _ _ _ _ q39 q36 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q35 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q43 := Oom.fuse_left _ _ _ _ _ _ q24 q7 (Int.ofNat 4) (Int.ofNat 4) rfl
                             have q44 := Oom.fuse_left _ _ _ _ _ _ q43 q9 (Int.negSucc 10019) (Int.negSucc 10019) rfl
                             have q45 := Oom.fuse_left _ _ _ _ _ _ q44 q11 (Int.ofNat 10) (Int.ofNat 10) rfl
                             have q46 := Oom.fuse_left _ _ _ _ _ _ q45 q13 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q47 := Oom.fuse_left _ _ _ _ _ _ q46 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q48 := Oom.fuse_left _ _ _ _ _ _ q47 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q36 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                             let q53 := Oom.L c.T
                             let q54 := Oom.L (c.P / c.q)
                             let q56 := Oom.dot (Int.negSucc 0) q37 Oom.dotZ
                             let q57 := Oom.dot (Int.negSucc 0) Oom.dotU q56
                             have q59 := fun (q52 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q37 (Oom.dot (Int.negSucc 0) q53 (Oom.dot (Int.ofNat 1) q54 Oom.dotZ))))) (q55 : Oom.Miss false q57) => And.left
                               (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ q2)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q37 _ _ _ (@Oom.Order.step _ _ q54 q53 _ _ rfl) rfl) q52) q55
                             have q60 := Oom.fuse_left _ _ _ _ _ _ q16 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q61 := Oom.fuse_left _ _ _ _ _ _ q60 q53 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q37 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q64 := Oom.fuse_cancel _ _ _ _ _ _ q45 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q65 := Oom.fuse_left _ _ _ _ _ _ q64 q15 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q66 := Oom.fuse_left _ _ _ _ _ _ q65 q54 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 q53 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             let q70 := Oom.L c.q
                             let q71 := Oom.L c.P
                             let q73 := Oom.dot (Int.negSucc 0) q54 Oom.dotZ
                             have q75 := fun (q69 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q54 (Oom.dot (Int.negSucc 0) q70 (Oom.dot (Int.ofNat 1) q71 Oom.dotZ))))) (q72 : Oom.Miss false (Oom.dot
                               (Int.negSucc 0) Oom.dotU q73)) => And.left (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.P / c.q))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q54 _ _ _ (@Oom.Order.step _ _ q71 q70 _ _ rfl) rfl) q69) q72
                             have q76 := Oom.fuse_right _ _ _ _ _ _ q12 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q77 := Oom.fuse_left _ _ _ _ _ _ q76 q71 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q78 := Oom.fuse_left _ _ _ _ _ _ q77 q70 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 q54 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q81 := Oom.fuse_both _ _ _ _ _ _ q43 q9 (Int.negSucc 10019) (Int.ofNat 20) (Int.negSucc 9999) rfl
                             have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q11 (Int.ofNat 10) (Int.negSucc 9) rfl
                             have q83 := Oom.fuse_left _ _ _ _ _ _ q82 q15 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q84 := Oom.fuse_left _ _ _ _ _ _ q83 q71 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q70 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q87 := Oom.fuse_cancel _ _ _ _ _ _ q25 q9 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                             have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 q71 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             let q91 := 2 ^ c.h
                             let q92 := Oom.L (q91 * c.h / c.s ^ 4)
                             have q93 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                             have q94 := Oom.fuse_right _ _ _ _ _ _ q93 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q95 := Oom.fuse_left _ _ _ _ _ _ q94 q92 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q96 := Oom.fuse_cancel _ _ _ _ _ _ q95 q71 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             let q99 := Oom.L (c.s ^ 4)
                             let q100 := Oom.L (q91 * c.h)
                             let q102 := Oom.dot (Int.negSucc 0) q92 Oom.dotZ
                             have q104 := fun (q98 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q92 (Oom.dot (Int.negSucc 0) q99 (Oom.dot (Int.ofNat 1) q100 Oom.dotZ))))) (q101 : Oom.Miss false (Oom.dot
                               (Int.negSucc 0) Oom.dotU q102)) => And.left (@Oom.Laws.L_div_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q92 _ _ _ (@Oom.Order.step _ _ q100 q99 _ _ rfl) rfl) q98) q101
                             have q105 := Oom.fuse_left _ _ _ _ _ _ q94 q100 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q106 := Oom.fuse_left _ _ _ _ _ _ q105 q99 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q107 := Oom.fuse_cancel _ _ _ _ _ _ q106 q92 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q109 := Oom.fuse_left _ _ _ _ _ _ q25 q9 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                             have q110 := Oom.fuse_left _ _ _ _ _ _ q109 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q111 := Oom.fuse_left _ _ _ _ _ _ q110 q100 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q112 := Oom.fuse_cancel _ _ _ _ _ _ q111 q99 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q113 := Oom.fuse_both _ _ _ _ _ _ q112 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q114 := Oom.fuse_cancel _ _ _ _ _ _ q24 q9 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                             have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 q100 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             let q119 := Oom.L c.h
                             let q121 := Oom.dot (Int.negSucc 0) q100 Oom.dotZ
                             have q122 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q91 * c.h))
                             have q124 := fun (q118 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q100 (Oom.dot (Int.ofNat 1) q119 (Oom.dot (Int.ofNat 1) (Oom.L q91) Oom.dotZ))))) (q120 : Oom.Miss false (Oom.dot
                               (Int.negSucc 0) Oom.dotU q121)) => And.left q122 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q100 _ _ _ (@Oom.Order.step _ _ _ q119 _ _ rfl) rfl) q118) q120
                             have q125 := Oom.fuse_right _ _ _ _ _ _ q6 q9 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                             have q126 := Oom.fuse_right _ _ _ _ _ _ q125 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q127 := Oom.fuse_left _ _ _ _ _ _ q126 (Oom.L q91) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q128 := Oom.fuse_left _ _ _ _ _ _ q127 q119 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q129 := Oom.fuse_cancel _ _ _ _ _ _ q128 q100 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q131 := Oom.fuse_left _ _ _ _ _ _ q114 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q132 := Oom.fuse_left _ _ _ _ _ _ q131 (Oom.L q91) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q133 := Oom.fuse_cancel _ _ _ _ _ _ q132 q119 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q135 := Oom.fuse_cancel _ _ _ _ _ _ q24 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q136 := Oom.fuse_cancel _ _ _ _ _ _ q135 (Oom.L q91) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q138 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q91) (Oom.dot (Int.ofNat 1) q15 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q91))
                             have q139 := Oom.fuse_pos _ _ _ _ _ _ q137 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q138
                             have q140 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                             have q141 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                             have q142 := Oom.fuse_right _ _ _ _ _ _ q141 q9 (Int.ofNat 10000) (Int.negSucc 0) rfl
                             let q143 := Oom.L c.p
                             have q144 := Oom.fuse_left _ _ _ _ _ _ q142 q143 (Int.ofNat 10000) (Int.ofNat 1) rfl
                             let q145 := Oom.L (c.p ^ shield 10000)
                             have q146 := Oom.fuse_cancel _ _ _ _ _ _ q144 q145 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q148 := Oom.fuse_right _ _ _ _ _ _ q6 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q149 := Oom.fuse_left _ _ _ _ _ _ q148 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q150 := Oom.fuse_cancel _ _ _ _ _ _ q149 q143 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q152 := Oom.fuse_cancel _ _ _ _ _ _ q24 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q153 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q155 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                             have q156 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q9 Oom.dotZ)) :) q155
                             have q157 := Oom.fuse_pos _ _ _ _ _ _ q154 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q156
                             have q158 := Oom.fuse_neg _ _ _ _ _ _ q151 rfl rfl rfl false false q157
                             have q159 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q143 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                               (p_eq c))) q158
                             have q160 := Oom.fuse_cancel _ _ _ _ _ _ q152 q143 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q162 := Oom.fuse_pos _ _ _ _ _ _ q161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q159)
                             have q163 := Oom.fuse_neg _ _ _ _ _ _ q147 rfl rfl rfl false false q162
                             have q164 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                             have q165 := Oom.fuse_right _ _ _ _ _ _ q164 q7 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                             have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 q9 (Int.negSucc 9999) (Int.ofNat 1) rfl
                             have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q168 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
                             have q169 := Oom.fuse_right _ _ _ _ _ _ q168 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                               (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                             have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 q7 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q174 := fun (q172 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                               (M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q172)
                             have q175 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                             have q176 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q175)
                             have q177 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                             have q179 := Oom.fuse_pos _ _ _ _ _ _ q178 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q176
                             have q180 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                             have q183 := Oom.fuse_neg _ _ _ _ _ _ q182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q179
                             have q184 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q174 q183)
                             have q185 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                             have q186 := Oom.fuse_cancel _ _ _ _ _ _ q185 (Oom.V c.M) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q187 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             have q188 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q187
                             have q189 := Oom.fuse_pos _ _ _ _ _ _ q188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q184
                             let q191 := Oom.V (shield 1000000000000000000 * c.dS)
                             have q193 := fun (q190 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) q191 Oom.dotZ)))) => Oom.Laws.V_le _ _ (S_lower c) (@Oom.Order.restore _ _ _ _
                               (@Oom.Order.step _ _ q191 q7 _ _ rfl) q190)
                             have q194 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                               (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                             have q195 := Oom.fuse_left _ _ _ _ _ _ q194 q191 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q196 := Oom.fuse_cancel _ _ _ _ _ _ q195 q7 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q197 := Oom.fuse_both _ _ _ _ _ _ q196 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q198 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                             have q199 := Oom.fuse_right _ _ _ _ _ _ q198 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                               (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                             have q200 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                             have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 q191 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             let q204 := Oom.V (shield 1000000000000000000 * c.R)
                             have q206 := fun (q203 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q204 Oom.dotZ)))) => Oom.Laws.V_le _ _ (dS_lower c)
                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q204 _ _ _ rfl) q203)
                             have q207 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                             have q208 := Oom.fuse_left _ _ _ _ _ _ q207 q204 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q209 := Oom.fuse_cancel _ _ _ _ _ _ q208 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q210 := Oom.fuse_both _ _ _ _ _ _ q209 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q211 := Oom.fuse_right _ _ _ _ _ _ q198 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                             have q212 := Oom.fuse_left _ _ _ _ _ _ q211 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                             have q213 := Oom.fuse_cancel _ _ _ _ _ _ q212 q204 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q214 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             let q216 := Oom.V (shield 1000000000000000000 * c.R0)
                             have q218 := fun (q215 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q216 Oom.dotZ)))) => Oom.Laws.V_le _ _ (R_lower c) (@Oom.Order.restore _ _ _ _
                               (@Oom.Order.step _ _ q216 _ _ _ rfl) q215)
                             have q219 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                             have q220 := Oom.fuse_left _ _ _ _ _ _ q219 q216 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q221 := Oom.fuse_cancel _ _ _ _ _ _ q220 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q222 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q223 := Oom.fuse_right _ _ _ _ _ _ q198 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                             have q224 := Oom.fuse_left _ _ _ _ _ _ q223 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                             have q225 := Oom.fuse_cancel _ _ _ _ _ _ q224 q216 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q226 := Oom.fuse_both _ _ _ _ _ _ q225 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q229 := fun (q227 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.M)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                               (R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q227)
                             have q230 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                             have q231 := Oom.fuse_left _ _ _ _ _ _ q230 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q232 := Oom.fuse_cancel _ _ _ _ _ _ q231 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q234 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.V c.M) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                             have q235 := Oom.fuse_cancel _ _ _ _ _ _ q234 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q236 := Oom.fuse_both _ _ _ _ _ _ q235 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q237 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.M)) (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))
                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                             have q238 := Oom.fuse_pos _ _ _ _ _ _ q236 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q237
                             have q239 := Oom.fuse_neg _ _ _ _ _ _ q233 rfl rfl rfl false false q238
                             have q240 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q229 q239)
                             have q241 := Oom.fuse_cancel _ _ _ _ _ _ q234 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q243 := Oom.fuse_pos _ _ _ _ _ _ q242 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q240
                             have q244 := Oom.fuse_neg _ _ _ _ _ _ q226 rfl rfl rfl false false q243
                             have q245 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q216 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q244
                             have q246 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.V c.M) (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                             have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 q216 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q249 := Oom.fuse_pos _ _ _ _ _ _ q248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q245)
                             have q250 := Oom.fuse_neg _ _ _ _ _ _ q222 rfl rfl rfl false false q249
                             have q251 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q218 q250)
                             have q252 := Oom.fuse_cancel _ _ _ _ _ _ q246 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q253 := Oom.fuse_both _ _ _ _ _ _ q252 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q254 := Oom.fuse_pos _ _ _ _ _ _ q253 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q251
                             have q255 := Oom.fuse_neg _ _ _ _ _ _ q214 rfl rfl rfl false false q254
                             have q256 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q204 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q255
                             have q257 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.V c.M) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                             have q258 := Oom.fuse_cancel _ _ _ _ _ _ q257 q204 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q259 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q260 := Oom.fuse_pos _ _ _ _ _ _ q259 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q256)
                             have q261 := Oom.fuse_neg _ _ _ _ _ _ q210 rfl rfl rfl false false q260
                             have q262 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q206 q261)
                             have q263 := Oom.fuse_cancel _ _ _ _ _ _ q257 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q264 := Oom.fuse_both _ _ _ _ _ _ q263 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q265 := Oom.fuse_pos _ _ _ _ _ _ q264 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q262
                             have q266 := Oom.fuse_neg _ _ _ _ _ _ q202 rfl rfl rfl false false q265
                             have q267 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q191 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q266
                             have q268 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.V c.M) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                               (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                             have q269 := Oom.fuse_cancel _ _ _ _ _ _ q268 q191 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q271 := Oom.fuse_pos _ _ _ _ _ _ q270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q267)
                             have q272 := Oom.fuse_neg _ _ _ _ _ _ q197 rfl rfl rfl false false q271
                             have q273 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q193 q272)
                             have q274 := Oom.fuse_pos _ _ _ _ _ _ q171 rfl rfl rfl true _ q189 q273
                             have q277 := fun (q275 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                               (dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q9 _ _ rfl) q275)
                             have q278 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                             have q279 := Oom.fuse_left _ _ _ _ _ _ q278 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q280 := Oom.fuse_cancel _ _ _ _ _ _ q279 q9 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q281 := Oom.fuse_both _ _ _ _ _ _ q280 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q282 := Oom.fuse_cancel _ _ _ _ _ _ q24 q7 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                             have q283 := Oom.fuse_cancel _ _ _ _ _ _ q282 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q285 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q7 Oom.dotZ)))
                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                             have q286 := Oom.fuse_pos _ _ _ _ _ _ q284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q285
                             have q287 := Oom.fuse_neg _ _ _ _ _ _ q281 rfl rfl rfl false false q286
                             have q288 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q277 q287)
                             have q289 := Oom.fuse_pos _ _ _ _ _ _ q167 rfl rfl rfl true _ q274 q288
                             have q290 := Oom.fuse_cancel _ _ _ _ _ _ q125 q145 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q291 := Oom.fuse_both _ _ _ _ _ _ q290 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q292 := Oom.fuse_neg _ _ _ _ _ _ q291 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q289
                             let q293 := Oom.dot (Int.negSucc 0) q145 Oom.dotZ
                             have q294 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q145 (Oom.dot (Int.ofNat 10000) q143 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                               (Int.negSucc 0) Oom.dotU q293)) _ q140 q163 q292
                             have q295 := Oom.fuse_cancel _ _ _ _ _ _ q114 q145 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q297 := Oom.fuse_pos _ _ _ _ _ _ q296 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q294)
                             have q298 := Oom.fuse_left _ _ _ _ _ _ q125 q145 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q299 := Oom.fuse_cancel _ _ _ _ _ _ q298 q119 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q301 := Oom.fuse_neg _ _ _ _ _ _ q300 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q297
                             have q302 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q119 (Oom.dot (Int.ofNat 1) q145 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (h_eq c))) q301
                             have q303 := Oom.fuse_pos _ _ _ _ _ _ q134 rfl rfl rfl true _ q139 (Oom.FM.Forward.toHolds _ _ q302)
                             have q304 := Oom.fuse_neg _ _ _ _ _ _ q130 rfl rfl rfl false false q303
                             have q305 := Oom.fuse_left _ _ _ _ _ _ q24 q9 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                             have q306 := Oom.fuse_right _ _ _ _ _ _ q305 q13 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                             have q307 := Oom.fuse_cancel _ _ _ _ _ _ q306 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q309 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                             have q310 := Oom.fuse_left _ _ _ _ _ _ q309 q9 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                             have q311 := Oom.fuse_right _ _ _ _ _ _ q310 q11 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                             have q312 := Oom.fuse_cancel _ _ _ _ _ _ q311 q13 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                             have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q314 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                             have q315 := Oom.fuse_both _ _ _ _ _ _ q314 q9 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                             have q316 := Oom.fuse_cancel _ _ _ _ _ _ q315 q11 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q317 := Oom.fuse_both _ _ _ _ _ _ q316 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q318 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                             have q319 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999)
                             have q320 := Oom.fuse_right _ _ _ _ _ _ q318 q7 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q319
                             have q321 := Oom.fuse_cancel _ _ _ _ _ _ q320 q9 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q322 := Oom.fuse_both _ _ _ _ _ _ q321 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q323 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000) (Int.ofNat 1)
                             have q324 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                             have q325 := Oom.fuse_right _ _ _ _ _ _ q323 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                               (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q324
                             have q326 := Oom.fuse_cancel _ _ _ _ _ _ q325 q7 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q327 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q328 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                             have q329 := Oom.fuse_cancel _ _ _ _ _ _ q328 (Oom.V c.M)
                               (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q330 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             have q331 := Oom.fuse_both _ _ _ _ _ _ q329 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q330
                             have q332 := Oom.fuse_pos _ _ _ _ _ _ q331 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q184
                             have q333 := Oom.fuse_pos _ _ _ _ _ _ q327 rfl rfl rfl true _ q332 q273
                             have q334 := Oom.fuse_pos _ _ _ _ _ _ q322 rfl rfl rfl true _ q333 q288
                             have q337 := fun (q335 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                               (dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q11 _ _ rfl) q335)
                             have q338 := Oom.fuse_right _ _ _ _ _ _ q6 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                             have q339 := Oom.fuse_left _ _ _ _ _ _ q338 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q340 := Oom.fuse_cancel _ _ _ _ _ _ q339 q11 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q342 := Oom.fuse_cancel _ _ _ _ _ _ q24 q9 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                             have q343 := Oom.fuse_cancel _ _ _ _ _ _ q342 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q344 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q345 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q9 Oom.dotZ)))
                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                             have q346 := Oom.fuse_pos _ _ _ _ _ _ q344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q345
                             have q347 := Oom.fuse_neg _ _ _ _ _ _ q341 rfl rfl rfl false false q346
                             have q348 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q337 q347)
                             have q349 := Oom.fuse_pos _ _ _ _ _ _ q317 rfl rfl rfl true _ q334 q348
                             have q352 := fun (q350 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q13 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dJ)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                               (dT_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q13 _ _ rfl) q350)
                             have q353 := Oom.fuse_right _ _ _ _ _ _ q6 q11 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                             have q354 := Oom.fuse_left _ _ _ _ _ _ q353 (Oom.V (shield 1000000000000000000 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q355 := Oom.fuse_cancel _ _ _ _ _ _ q354 q13 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q356 := Oom.fuse_both _ _ _ _ _ _ q355 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q357 := Oom.fuse_cancel _ _ _ _ _ _ q24 q11 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                             have q358 := Oom.fuse_cancel _ _ _ _ _ _ q357 (Oom.V (shield 1000000000000000000 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q359 := Oom.fuse_both _ _ _ _ _ _ q358 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q360 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dJ)) (Oom.dot (Int.negSucc 999999999999999999) q11 Oom.dotZ)))
                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                             have q361 := Oom.fuse_pos _ _ _ _ _ _ q359 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q360
                             have q362 := Oom.fuse_neg _ _ _ _ _ _ q356 rfl rfl rfl false false q361
                             have q363 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q352 q362)
                             have q364 := Oom.fuse_pos _ _ _ _ _ _ q313 rfl rfl rfl true _ q349 q363
                             have q367 := fun (q365 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q15 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dT)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                               (h_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q15 _ _ rfl) q365)
                             have q368 := Oom.fuse_right _ _ _ _ _ _ q6 q13 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                             have q369 := Oom.fuse_left _ _ _ _ _ _ q368 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q370 := Oom.fuse_cancel _ _ _ _ _ _ q369 q15 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q371 := Oom.fuse_both _ _ _ _ _ _ q370 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q372 := Oom.fuse_cancel _ _ _ _ _ _ q24 q13 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                             have q373 := Oom.fuse_cancel _ _ _ _ _ _ q372 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q374 := Oom.fuse_both _ _ _ _ _ _ q373 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q375 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dT)) (Oom.dot (Int.negSucc 999999999999999999) q13 Oom.dotZ)))
                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                             have q376 := Oom.fuse_pos _ _ _ _ _ _ q374 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q375
                             have q377 := Oom.fuse_neg _ _ _ _ _ _ q371 rfl rfl rfl false false q376
                             have q378 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q367 q377)
                             have q379 := Oom.fuse_pos _ _ _ _ _ _ q308 rfl rfl rfl true _ q364 q378
                             have q380 := Oom.fuse_cancel _ _ _ _ _ _ q126 q100 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q382 := Oom.fuse_neg _ _ _ _ _ _ q381 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q379
                             have q383 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q124 q304 q382)
                             have q384 := Oom.fuse_pos _ _ _ _ _ _ q117 rfl rfl rfl true _ Oom.miss_zero q383
                             have q385 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                             have q386 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                             have q387 := Oom.fuse_right _ _ _ _ _ _ q386 q7 (Int.negSucc 3) (Int.ofNat 1) rfl
                             have q388 := Oom.fuse_left _ _ _ _ _ _ q387 (Oom.L c.s) (Int.negSucc 3) (Int.negSucc 0) rfl
                             have q389 := Oom.fuse_cancel _ _ _ _ _ _ q388 q99 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q390 := Oom.fuse_both _ _ _ _ _ _ q389 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q393 := fun (q391 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.s) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                               (Oom.eq_bwd _ _ (s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q391)
                             have q394 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q395 := Oom.fuse_left _ _ _ _ _ _ q394 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q396 := Oom.fuse_cancel _ _ _ _ _ _ q395 (Oom.L c.s) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q397 := Oom.fuse_both _ _ _ _ _ _ q396 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q398 := Oom.fuse_cancel _ _ _ _ _ _ q24 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q399 := Oom.fuse_cancel _ _ _ _ _ _ q398 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q400 := Oom.fuse_both _ _ _ _ _ _ q399 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q401 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
                             have q402 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) q7 Oom.dotZ)) :) q401
                             have q403 := Oom.fuse_pos _ _ _ _ _ _ q400 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q402
                             have q404 := Oom.fuse_neg _ _ _ _ _ _ q397 rfl rfl rfl false false q403
                             have q405 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q393 q404)
                             have q406 := Oom.fuse_cancel _ _ _ _ _ _ q398 (Oom.L c.s) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q407 := Oom.fuse_both _ _ _ _ _ _ q406 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q408 := Oom.fuse_pos _ _ _ _ _ _ q407 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q405
                             have q409 := Oom.fuse_neg _ _ _ _ _ _ q390 rfl rfl rfl false false q408
                             have q410 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q99 (Oom.dot (Int.negSucc 3) (Oom.L c.s) Oom.dotZ)))) _ q385 q409
                             have q411 := Oom.fuse_pos _ _ _ _ _ _ q113 rfl rfl rfl true _ q384 (Oom.FM.Forward.toHolds _ _ q410)
                             have q412 := Oom.fuse_neg _ _ _ _ _ _ q108 rfl rfl rfl false false q411
                             have q413 := Oom.fuse_left _ _ _ _ _ _ q43 q9 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                             have q414 := Oom.fuse_right _ _ _ _ _ _ q413 q13 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                             have q415 := Oom.fuse_cancel _ _ _ _ _ _ q414 q15 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q417 := Oom.fuse_left _ _ _ _ _ _ q309 q7 (Int.ofNat 4) (Int.ofNat 4) rfl
                             have q418 := Oom.fuse_left _ _ _ _ _ _ q417 q9 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                             have q419 := Oom.fuse_right _ _ _ _ _ _ q418 q11 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                             have q420 := Oom.fuse_cancel _ _ _ _ _ _ q419 q13 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q421 := Oom.fuse_both _ _ _ _ _ _ q420 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q422 := Oom.fuse_left _ _ _ _ _ _ q314 q7 (Int.ofNat 4) (Int.ofNat 4) rfl
                             have q423 := Oom.fuse_both _ _ _ _ _ _ q422 q9 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                             have q424 := Oom.fuse_cancel _ _ _ _ _ _ q423 q11 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q425 := Oom.fuse_both _ _ _ _ _ _ q424 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q426 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                             have q427 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                             have q428 := Oom.fuse_right _ _ _ _ _ _ q426 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                               (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q427
                             have q429 := Oom.fuse_cancel _ _ _ _ _ _ q428 q7 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q430 := Oom.fuse_both _ _ _ _ _ _ q429 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q431 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                               (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                             have q432 := Oom.fuse_cancel _ _ _ _ _ _ q431 (Oom.V c.M)
                               (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q433 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             have q434 := Oom.fuse_both _ _ _ _ _ _ q432 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q433
                             have q435 := Oom.fuse_pos _ _ _ _ _ _ q434 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q184
                             have q436 := Oom.fuse_pos _ _ _ _ _ _ q430 rfl rfl rfl true _ q435 q273
                             have q437 := Oom.fuse_both _ _ _ _ _ _ q318 q7 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
                             have q438 := Oom.fuse_cancel _ _ _ _ _ _ q437 q9 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q439 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q440 := Oom.fuse_pos _ _ _ _ _ _ q439 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q436 q288
                             have q441 := Oom.fuse_pos _ _ _ _ _ _ q425 rfl rfl rfl true _ q440 q348
                             have q442 := Oom.fuse_pos _ _ _ _ _ _ q421 rfl rfl rfl true _ q441 q363
                             have q443 := Oom.fuse_pos _ _ _ _ _ _ q416 rfl rfl rfl true _ q442 q378
                             have q444 := Oom.fuse_cancel _ _ _ _ _ _ q94 q92 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q445 := Oom.fuse_both _ _ _ _ _ _ q444 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q446 := Oom.fuse_neg _ _ _ _ _ _ q445 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q443
                             have q447 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q104 q412 q446)
                             have q448 := Oom.fuse_cancel _ _ _ _ _ _ q88 q92 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q449 := Oom.fuse_both _ _ _ _ _ _ q448 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q450 := Oom.fuse_pos _ _ _ _ _ _ q449 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q447
                             have q451 := Oom.fuse_neg _ _ _ _ _ _ q97 rfl rfl rfl false false q450
                             have q452 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q71 (Oom.dot (Int.ofNat 1) q92 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@P_eq c))) q451
                             have q453 := Oom.fuse_pos _ _ _ _ _ _ q90 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q452)
                             let q455 := Oom.L (c.H / c.p ^ 20)
                             let q456 := Oom.dot (Int.negSucc 0) q455 Oom.dotZ
                             have q458 := fun (q454 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q70 q456))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (q_eq c))) (@Oom.Order.restore _ _ _ _
                               (@Oom.Order.step _ _ q455 q70 _ q456 rfl) q454)
                             have q459 := Oom.fuse_right _ _ _ _ _ _ q6 q9 (Int.ofNat 20) (Int.negSucc 19) rfl
                             have q460 := Oom.fuse_right _ _ _ _ _ _ q459 q11 (Int.negSucc 9) (Int.ofNat 10) rfl
                             have q461 := Oom.fuse_left _ _ _ _ _ _ q460 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q462 := Oom.fuse_cancel _ _ _ _ _ _ q461 q70 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q463 := Oom.fuse_both _ _ _ _ _ _ q462 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q464 := Oom.fuse_cancel _ _ _ _ _ _ q24 q9 (Int.negSucc 19) (Int.ofNat 20) rfl
                             have q465 := Oom.fuse_cancel _ _ _ _ _ _ q464 q11 (Int.ofNat 10) (Int.negSucc 9) rfl
                             have q466 := Oom.fuse_cancel _ _ _ _ _ _ q465 q455 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q467 := Oom.fuse_both _ _ _ _ _ _ q466 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             let q469 := Oom.L (c.p ^ 20)
                             let q471 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q469 Oom.dotZ)
                             have q472 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                             have q473 := Oom.binary_eq _ _ (H_eq c) (Binary.pow c.dH q472)
                             have q474 := Oom.binary_eq _ _ (p_eq c) (Binary.pow c.dp q472)
                             have q476 := fun (q468 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q455 (Oom.dot (Int.ofNat 1) q469 (Oom.dot (Int.negSucc 0) (Oom.L c.H) Oom.dotZ))))) (q470 : Oom.Miss false q471) =>
                               Oom.Laws.L_div_exact _ _ _ rfl q473 (Binary.pow 20 q474) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q455 _ _ _ (@Oom.Order.step _ _ _ q469 _ _ rfl) rfl) q468) q470
                             have q477 := Oom.fuse_left _ _ _ _ _ _ q460 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q478 := Oom.fuse_left _ _ _ _ _ _ q477 q469 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q479 := Oom.fuse_cancel _ _ _ _ _ _ q478 q455 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q480 := Oom.fuse_both _ _ _ _ _ _ q479 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q481 := Oom.fuse_left _ _ _ _ _ _ q464 q11 (Int.ofNat 10) (Int.ofNat 10) rfl
                             have q482 := Oom.fuse_left _ _ _ _ _ _ q481 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q483 := Oom.fuse_cancel _ _ _ _ _ _ q482 q469 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q484 := Oom.fuse_both _ _ _ _ _ _ q483 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             let q486 := Oom.L (2 ^ c.dH)
                             have q488 := fun (q485 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) q486 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                               (H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q486 _ _ _ rfl) q485)
                             have q489 := Oom.fuse_right _ _ _ _ _ _ q6 q11 (Int.negSucc 9) (Int.ofNat 10) rfl
                             have q490 := Oom.fuse_left _ _ _ _ _ _ q489 q486 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q491 := Oom.fuse_cancel _ _ _ _ _ _ q490 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q492 := Oom.fuse_both _ _ _ _ _ _ q491 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q493 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH :))
                             have q496 := fun (q494 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dH) (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _
                               (Oom.eq_bwd _ _ (dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q494)
                             have q497 := Oom.fuse_cancel _ _ _ _ _ _ q24 q11 (Int.ofNat 10) (Int.negSucc 9) rfl
                             have q498 := Oom.fuse_cancel _ _ _ _ _ _ q497 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q499 := Oom.fuse_both _ _ _ _ _ _ q498 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q500 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                             have q501 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (10 * c.dJ)) (Oom.dot (Int.negSucc 9) q11 Oom.dotZ))) q500
                             have q502 := Oom.fuse_pos _ _ _ _ _ _ q499 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q501
                             have q503 := Oom.fuse_left _ _ _ _ _ _ q489 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q504 := Oom.fuse_cancel _ _ _ _ _ _ q503 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q505 := Oom.fuse_both _ _ _ _ _ _ q504 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q506 := Oom.fuse_neg _ _ _ _ _ _ q505 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q502
                             have q507 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q496 q506)
                             have q508 := Oom.fuse_cancel _ _ _ _ _ _ q497 (Oom.V c.dH) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q509 := Oom.fuse_both _ _ _ _ _ _ q508 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q510 := Oom.fuse_pos _ _ _ _ _ _ q509 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q507
                             have q511 := Oom.fuse_left _ _ _ _ _ _ q489 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q512 := Oom.fuse_cancel _ _ _ _ _ _ q511 q486 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q513 := Oom.fuse_both _ _ _ _ _ _ q512 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q514 := Oom.fuse_neg _ _ _ _ _ _ q513 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q510
                             have q515 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q486 (Oom.dot (Int.negSucc 0) (Oom.V c.dH) Oom.dotZ)))) _ q493 q514
                             have q516 := Oom.fuse_cancel _ _ _ _ _ _ q497 q486 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q517 := Oom.fuse_both _ _ _ _ _ _ q516 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q518 := Oom.fuse_pos _ _ _ _ _ _ q517 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q515)
                             have q519 := Oom.fuse_neg _ _ _ _ _ _ q492 rfl rfl rfl false false q518
                             have q520 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q488 q519)
                             have q521 := Oom.fuse_cancel _ _ _ _ _ _ q497 (Oom.L c.H) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q522 := Oom.fuse_both _ _ _ _ _ _ q521 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q523 := Oom.fuse_pos _ _ _ _ _ _ q522 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q520
                             have q524 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ 20 :)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                             have q525 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20)
                             have q526 := Oom.fuse_right _ _ _ _ _ _ q525 q9 (Int.ofNat 20) (Int.negSucc 0) rfl
                             have q527 := Oom.fuse_left _ _ _ _ _ _ q526 q143 (Int.ofNat 20) (Int.ofNat 1) rfl
                             have q528 := Oom.fuse_cancel _ _ _ _ _ _ q527 q469 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q529 := Oom.fuse_both _ _ _ _ _ _ q528 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q530 := Oom.fuse_neg _ _ _ _ _ _ q529 rfl rfl rfl false false q162
                             have q531 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20) (Int.ofNat 1)
                             have q532 := Oom.fuse_right _ _ _ _ _ _ q531 q7 (Int.negSucc 999999999999999999) (Int.negSucc 19999999999999999999) rfl
                             have q533 := Oom.fuse_cancel _ _ _ _ _ _ q532 q9 (Int.negSucc 19) (Int.ofNat 1) rfl
                             have q534 := Oom.fuse_both _ _ _ _ _ _ q533 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q535 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000) (Int.ofNat 1)
                             have q536 := Oom.fuse_right _ _ _ _ _ _ q535 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                               (Int.negSucc 19999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                             have q537 := Oom.fuse_cancel _ _ _ _ _ _ q536 q7 (Int.negSucc 19999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q538 := Oom.fuse_both _ _ _ _ _ _ q537 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q539 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                             have q540 := Oom.fuse_cancel _ _ _ _ _ _ q539 (Oom.V c.M) (Int.negSucc 19999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q541 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             have q542 := Oom.fuse_both _ _ _ _ _ _ q540 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q541
                             have q543 := Oom.fuse_pos _ _ _ _ _ _ q542 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q184
                             have q544 := Oom.fuse_pos _ _ _ _ _ _ q538 rfl rfl rfl true _ q543 q273
                             have q545 := Oom.fuse_pos _ _ _ _ _ _ q534 rfl rfl rfl true _ q544 q288
                             have q546 := Oom.fuse_cancel _ _ _ _ _ _ q459 q469 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q547 := Oom.fuse_both _ _ _ _ _ _ q546 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q548 := Oom.fuse_neg _ _ _ _ _ _ q547 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q545
                             have q549 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q469 (Oom.dot (Int.ofNat 20) q143 Oom.dotZ)))) (Oom.Miss false q471) _ q524 q530 q548
                             have q550 := Oom.fuse_pos _ _ _ _ _ _ q484 rfl rfl rfl true _ q523 (Oom.FM.Forward.toHolds _ _ q549)
                             have q551 := Oom.fuse_neg _ _ _ _ _ _ q480 rfl rfl rfl false false q550
                             have q552 := Oom.fuse_pos _ _ _ _ _ _ q534 rfl rfl rfl false _ (@Oom.fuse_pos _ _ _ _ _ _ q538 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ _ _ q542
                               (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.miss_neg _ _ (@Eq.refl Bool true)) q184) q273) q288
                             have q553 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ 20 :)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                             have q554 := Oom.fuse_right _ _ _ _ _ _ q525 q9 (Int.negSucc 19) (Int.ofNat 1) rfl
                             have q555 := Oom.fuse_left _ _ _ _ _ _ q554 q143 (Int.negSucc 19) (Int.negSucc 0) rfl
                             have q556 := Oom.fuse_cancel _ _ _ _ _ _ q555 q469 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q557 := Oom.fuse_both _ _ _ _ _ _ q556 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q560 := fun (q558 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q143 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                               (Oom.eq_bwd _ _ (p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q143 _ _ rfl) q558)
                             have q561 := Oom.fuse_right _ _ _ _ _ _ q6 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q562 := Oom.fuse_left _ _ _ _ _ _ q561 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q563 := Oom.fuse_cancel _ _ _ _ _ _ q562 q143 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q564 := Oom.fuse_both _ _ _ _ _ _ q563 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q565 := Oom.fuse_cancel _ _ _ _ _ _ q24 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q566 := Oom.fuse_cancel _ _ _ _ _ _ q565 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q567 := Oom.fuse_both _ _ _ _ _ _ q566 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q568 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                             have q569 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q9 Oom.dotZ)) :) q568
                             have q570 := Oom.fuse_pos _ _ _ _ _ _ q567 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q569
                             have q571 := Oom.fuse_neg _ _ _ _ _ _ q564 rfl rfl rfl false false q570
                             have q572 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q560 q571)
                             have q573 := Oom.fuse_cancel _ _ _ _ _ _ q565 q143 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q574 := Oom.fuse_both _ _ _ _ _ _ q573 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q575 := Oom.fuse_pos _ _ _ _ _ _ q574 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q572
                             have q576 := Oom.fuse_neg _ _ _ _ _ _ q557 rfl rfl rfl false false q575
                             have q577 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q469 (Oom.dot (Int.negSucc 19) q143 Oom.dotZ)))) _ q553 q576
                             have q578 := Oom.fuse_right _ _ _ _ _ _ q24 q9 (Int.negSucc 19) (Int.negSucc 19) rfl
                             have q579 := Oom.fuse_cancel _ _ _ _ _ _ q578 q469 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q580 := Oom.fuse_both _ _ _ _ _ _ q579 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q581 := Oom.fuse_pos _ _ _ _ _ _ q580 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q552 (Oom.FM.Forward.toHolds _ _ q577)
                             have q582 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q455 (Oom.dot (Int.negSucc 9) q11 (Oom.dot (Int.ofNat 20) q9 Oom.dotZ))))) _ q581
                             have q583 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q476 q551 q582)
                             have q584 := Oom.fuse_pos _ _ _ _ _ _ q467 rfl rfl rfl true _ Oom.miss_zero q583
                             have q585 := Oom.fuse_neg _ _ _ _ _ _ q463 rfl rfl rfl false false q584
                             have q586 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q458 q585)
                             have q587 := Oom.fuse_pos _ _ _ _ _ _ q86 rfl rfl rfl true _ q453 q586
                             have q588 := Oom.fuse_neg _ _ _ _ _ _ q80 rfl rfl rfl false false q587
                             have q589 := Oom.fuse_left _ _ _ _ _ _ q417 q9 (Int.negSucc 10019) (Int.negSucc 10019) rfl
                             have q590 := Oom.fuse_both _ _ _ _ _ _ q589 q11 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999989) rfl
                             have q591 := Oom.fuse_cancel _ _ _ _ _ _ q590 q13 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q592 := Oom.fuse_both _ _ _ _ _ _ q591 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q593 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999990) (Int.ofNat 1)
                             have q594 := Oom.fuse_left _ _ _ _ _ _ q593 q7 (Int.ofNat 4) (Int.ofNat 4) rfl
                             have q595 := Oom.fuse_both _ _ _ _ _ _ q594 q9 (Int.negSucc 10019) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999990000000000000010019) rfl
                             have q596 := Oom.fuse_cancel _ _ _ _ _ _ q595 q11 (Int.negSucc 999999999999999999999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q597 := Oom.fuse_both _ _ _ _ _ _ q596 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q598 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999990000000000000010020) (Int.ofNat 1)
                             have q599 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999990000000000000010019999999999999999995)
                             have q600 := Oom.fuse_both _ _ _ _ _ _ q598 q7 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999990000000000000010019999999999999999995) q599
                             have q601 := Oom.fuse_cancel _ _ _ _ _ _ q600 q9 (Int.negSucc 999999999999999999999999999999999990000000000000010019) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q602 := Oom.fuse_both _ _ _ _ _ _ q601 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q603 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999990000000000000010019999999999999999996) (Int.ofNat 1)
                             have q604 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999990000000000000010019999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                             have q605 := Oom.fuse_right _ _ _ _ _ _ q603 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                               (Int.negSucc 999999999999999999999999999999999990000000000000010019999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q604
                             have q606 := Oom.fuse_cancel _ _ _ _ _ _ q605 q7 (Int.negSucc 999999999999999999999999999999999990000000000000010019999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q607 := Oom.fuse_both _ _ _ _ _ _ q606 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q608 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999990000000000000010019999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                               (Int.ofNat 999999999999999999999999999999999990000000000000010019999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                             have q609 := Oom.fuse_cancel _ _ _ _ _ _ q608 (Oom.V c.M)
                               (Int.negSucc 999999999999999999999999999999999990000000000000010019999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q610 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999990000000000000010019999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             have q611 := Oom.fuse_both _ _ _ _ _ _ q609 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q610
                             have q612 := Oom.fuse_pos _ _ _ _ _ _ q611 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q184
                             have q613 := Oom.fuse_pos _ _ _ _ _ _ q607 rfl rfl rfl true _ q612 q273
                             have q614 := Oom.fuse_pos _ _ _ _ _ _ q602 rfl rfl rfl true _ q613 q288
                             have q615 := Oom.fuse_pos _ _ _ _ _ _ q597 rfl rfl rfl true _ q614 q348
                             have q616 := Oom.fuse_pos _ _ _ _ _ _ q592 rfl rfl rfl true _ q615 q363
                             have q617 := Oom.fuse_right _ _ _ _ _ _ q45 q13 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                             have q618 := Oom.fuse_cancel _ _ _ _ _ _ q617 q15 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q619 := Oom.fuse_both _ _ _ _ _ _ q618 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q620 := Oom.fuse_pos _ _ _ _ _ _ q619 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q616 q378
                             have q621 := Oom.fuse_cancel _ _ _ _ _ _ q76 q54 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q622 := Oom.fuse_both _ _ _ _ _ _ q621 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q623 := Oom.fuse_neg _ _ _ _ _ _ q622 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q620
                             have q624 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q75 q588 q623)
                             have q625 := Oom.fuse_cancel _ _ _ _ _ _ q27 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q626 := Oom.fuse_cancel _ _ _ _ _ _ q625 q54 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q627 := Oom.fuse_both _ _ _ _ _ _ q626 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q628 := Oom.fuse_pos _ _ _ _ _ _ q627 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q624
                             have q631 := fun (q629 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q53 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                               (Oom.eq_bwd _ _ (T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q53 _ _ rfl) q629)
                             have q632 := Oom.fuse_right _ _ _ _ _ _ q6 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q633 := Oom.fuse_left _ _ _ _ _ _ q632 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q634 := Oom.fuse_cancel _ _ _ _ _ _ q633 q53 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q635 := Oom.fuse_both _ _ _ _ _ _ q634 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q636 := Oom.fuse_cancel _ _ _ _ _ _ q24 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q637 := Oom.fuse_cancel _ _ _ _ _ _ q636 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q638 := Oom.fuse_both _ _ _ _ _ _ q637 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q639 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                             have q640 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.negSucc 0) q13 Oom.dotZ)) :) q639
                             have q641 := Oom.fuse_pos _ _ _ _ _ _ q638 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q640
                             have q642 := Oom.fuse_neg _ _ _ _ _ _ q635 rfl rfl rfl false false q641
                             have q643 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q631 q642)
                             have q644 := Oom.fuse_pos _ _ _ _ _ _ q68 rfl rfl rfl true _ q628 q643
                             have q645 := Oom.fuse_neg _ _ _ _ _ _ q63 rfl rfl rfl false false q644
                             have q646 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999) (Int.ofNat 1)
                             have q647 := Oom.fuse_left _ _ _ _ _ _ q646 q7 (Int.ofNat 4) (Int.ofNat 4) rfl
                             have q648 := Oom.fuse_left _ _ _ _ _ _ q647 q9 (Int.negSucc 10019) (Int.negSucc 10019) rfl
                             have q649 := Oom.fuse_both _ _ _ _ _ _ q648 q11 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998999999999999999989) rfl
                             have q650 := Oom.fuse_cancel _ _ _ _ _ _ q649 q13 (Int.negSucc 999999999999999998) (Int.ofNat 1) rfl
                             have q651 := Oom.fuse_both _ _ _ _ _ _ q650 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q652 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999998999999999999999990) (Int.ofNat 1)
                             have q653 := Oom.fuse_left _ _ _ _ _ _ q652 q7 (Int.ofNat 4) (Int.ofNat 4) rfl
                             have q654 := Oom.fuse_both _ _ _ _ _ _ q653 q9 (Int.negSucc 10019) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998999999999999999990000000000000010019) rfl
                             have q655 := Oom.fuse_cancel _ _ _ _ _ _ q654 q11 (Int.negSucc 999999999999999998999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q656 := Oom.fuse_both _ _ _ _ _ _ q655 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q657 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999998999999999999999990000000000000010020) (Int.ofNat 1)
                             have q658 := @Eq.refl ℤ (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995)
                             have q659 := Oom.fuse_both _ _ _ _ _ _ q657 q7 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995) q658
                             have q660 := Oom.fuse_cancel _ _ _ _ _ _ q659 q9 (Int.negSucc 999999999999999998999999999999999990000000000000010019) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q661 := Oom.fuse_both _ _ _ _ _ _ q660 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q662 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999998999999999999999990000000000000010019999999999999999996) (Int.ofNat 1)
                             have q663 := @Eq.refl ℤ (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                             have q664 := Oom.fuse_right _ _ _ _ _ _ q662 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                               (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q663
                             have q665 := Oom.fuse_cancel _ _ _ _ _ _ q664 q7 (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q666 := Oom.fuse_both _ _ _ _ _ _ q665 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q667 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999998999999999999999990000000000000010019999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                               (Int.ofNat 999999999999999998999999999999999990000000000000010019999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                             have q668 := Oom.fuse_cancel _ _ _ _ _ _ q667 (Oom.V c.M)
                               (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q669 := @Eq.refl ℤ (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             have q670 := Oom.fuse_both _ _ _ _ _ _ q668 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q669
                             have q671 := Oom.fuse_pos _ _ _ _ _ _ q670 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q184
                             have q672 := Oom.fuse_pos _ _ _ _ _ _ q666 rfl rfl rfl true _ q671 q273
                             have q673 := Oom.fuse_pos _ _ _ _ _ _ q661 rfl rfl rfl true _ q672 q288
                             have q674 := Oom.fuse_pos _ _ _ _ _ _ q656 rfl rfl rfl true _ q673 q348
                             have q675 := Oom.fuse_pos _ _ _ _ _ _ q651 rfl rfl rfl true _ q674 q363
                             have q676 := Oom.fuse_both _ _ _ _ _ _ q45 q13 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998) rfl
                             have q677 := Oom.fuse_cancel _ _ _ _ _ _ q676 q15 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q678 := Oom.fuse_both _ _ _ _ _ _ q677 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q679 := Oom.fuse_pos _ _ _ _ _ _ q678 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q675 q378
                             have q680 := Oom.fuse_cancel _ _ _ _ _ _ q16 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q681 := Oom.fuse_both _ _ _ _ _ _ q680 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q682 := Oom.fuse_neg _ _ _ _ _ _ q681 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q679
                             have q683 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q59 q645 q682)
                             have q684 := Oom.fuse_cancel _ _ _ _ _ _ q29 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q685 := Oom.fuse_both _ _ _ _ _ _ q684 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q686 := Oom.fuse_pos _ _ _ _ _ _ q685 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q683
                             let q689 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q36 Oom.dotZ)
                             have q690 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 * c.k))
                             have q692 := fun (q687 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q36 (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ))))) (q688 : Oom.Miss false q689) =>
                               And.left q690 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q36 _ _ _ (@Oom.Order.step _ _ _ q17 _ _ rfl) rfl) q687) q688
                             have q693 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q694 := Oom.fuse_cancel _ _ _ _ _ _ q693 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q695 := Oom.fuse_cancel _ _ _ _ _ _ q694 q36 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q696 := Oom.fuse_both _ _ _ _ _ _ q695 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q697 := Oom.fuse_neg _ _ _ _ _ _ q696 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q24 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                               (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true))))
                             have q698 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                             have q699 := Oom.fuse_cancel _ _ _ _ _ _ q698 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q700 := Oom.fuse_both _ _ _ _ _ _ q699 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q703 := fun (q701 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (k_lower c) (@Oom.Order.restore _ _ _ _
                               (@Oom.Order.step _ _ _ q17 _ _ rfl) q701)
                             have q704 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q705 := Oom.fuse_cancel _ _ _ _ _ _ q704 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q706 := Oom.fuse_both _ _ _ _ _ _ q705 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q707 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q708 := Oom.fuse_both _ _ _ _ _ _ q707 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q709 := Oom.fuse_pos _ _ _ _ _ _ q708 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
                             have q710 := Oom.fuse_neg _ _ _ _ _ _ q706 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q709
                             have q711 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q703 q710)
                             have q712 := Oom.fuse_pos _ _ _ _ _ _ q700 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q711
                             have q713 := Oom.fuse_right _ _ _ _ _ _ q6 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q714 := Oom.fuse_cancel _ _ _ _ _ _ q713 q36 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q715 := Oom.fuse_both _ _ _ _ _ _ q714 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
                             have q716 := Oom.fuse_neg _ _ _ _ _ _ q715 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q712
                             have q717 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q692 q697 q716)
                             have q718 := Oom.fuse_pos _ _ _ _ _ _ q51 rfl rfl rfl true _ q686 q717
                             have q719 := Oom.fuse_neg _ _ _ _ _ _ q42 rfl rfl rfl false false q718
                             have q720 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999) (Int.ofNat 2)
                             have q721 := Oom.fuse_left _ _ _ _ _ _ q720 q7 (Int.ofNat 4) (Int.ofNat 2) rfl
                             have q722 := Oom.fuse_left _ _ _ _ _ _ q721 q9 (Int.negSucc 10019) (Int.negSucc 5009) rfl
                             have q723 := Oom.fuse_both _ _ _ _ _ _ q722 q11 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 499999999999999999499999999999999994) rfl
                             have q724 := Oom.fuse_cancel _ _ _ _ _ _ q723 q13 (Int.negSucc 999999999999999998) (Int.ofNat 1) rfl
                             have q725 := Oom.fuse_both _ _ _ _ _ _ q724 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q726 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 499999999999999999499999999999999995) (Int.ofNat 1)
                             have q727 := Oom.fuse_left _ _ _ _ _ _ q726 q7 (Int.ofNat 2) (Int.ofNat 2) rfl
                             have q728 := Oom.fuse_both _ _ _ _ _ _ q727 q9 (Int.negSucc 5009) (Int.negSucc 999999999999999999) (Int.negSucc 499999999999999999499999999999999995000000000000005009) rfl
                             have q729 := Oom.fuse_cancel _ _ _ _ _ _ q728 q11 (Int.negSucc 499999999999999999499999999999999994) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q730 := Oom.fuse_both _ _ _ _ _ _ q729 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q731 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 499999999999999999499999999999999995000000000000005010) (Int.ofNat 1)
                             have q732 := @Eq.refl ℤ (Int.negSucc 499999999999999999499999999999999995000000000000005009999999999999999997)
                             have q733 := Oom.fuse_both _ _ _ _ _ _ q731 q7 (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 499999999999999999499999999999999995000000000000005009999999999999999997) q732
                             have q734 := Oom.fuse_cancel _ _ _ _ _ _ q733 q9 (Int.negSucc 499999999999999999499999999999999995000000000000005009) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q735 := Oom.fuse_both _ _ _ _ _ _ q734 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q736 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 499999999999999999499999999999999995000000000000005009999999999999999998) (Int.ofNat 1)
                             have q737 := @Eq.refl ℤ (Int.negSucc 499999999999999999499999999999999995000000000000005009999999999999999997999999999999999999999999999999999999999999999999999999999999999999999999)
                             have q738 := Oom.fuse_right _ _ _ _ _ _ q736 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                               (Int.negSucc 499999999999999999499999999999999995000000000000005009999999999999999997999999999999999999999999999999999999999999999999999999999999999999999999) q737
                             have q739 := Oom.fuse_cancel _ _ _ _ _ _ q738 q7 (Int.negSucc 499999999999999999499999999999999995000000000000005009999999999999999997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q740 := Oom.fuse_both _ _ _ _ _ _ q739 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q741 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 499999999999999999499999999999999995000000000000005009999999999999999998000000000000000000000000000000000000000000000000000000000000000000000000)
                               (Int.ofNat 499999999999999999499999999999999995000000000000005009999999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                             have q742 := Oom.fuse_cancel _ _ _ _ _ _ q741 (Oom.V c.M)
                               (Int.negSucc 499999999999999999499999999999999995000000000000005009999999999999999997999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q743 := @Eq.refl ℤ (Int.negSucc 499999999999999999499999999999999995000000000000005009999999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             have q744 := Oom.fuse_both _ _ _ _ _ _ q742 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q743
                             have q745 := Oom.fuse_pos _ _ _ _ _ _ q744 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q184
                             have q746 := Oom.fuse_pos _ _ _ _ _ _ q740 rfl rfl rfl true _ q745 q273
                             have q747 := Oom.fuse_pos _ _ _ _ _ _ q735 rfl rfl rfl true _ q746 q288
                             have q748 := Oom.fuse_pos _ _ _ _ _ _ q730 rfl rfl rfl true _ q747 q348
                             have q749 := Oom.fuse_pos _ _ _ _ _ _ q725 rfl rfl rfl true _ q748 q363
                             have q750 := Oom.fuse_both _ _ _ _ _ _ q677 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                             have q751 := Oom.fuse_pos _ _ _ _ _ _ q750 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q749 q378
                             have q752 := Oom.fuse_cancel _ _ _ _ _ _ q47 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q753 := Oom.fuse_both _ _ _ _ _ _ q752 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                             have q754 := Oom.fuse_pos _ _ _ _ _ _ q753 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q751 q711
                             have q755 := Oom.fuse_cancel _ _ _ _ _ _ q18 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q756 := Oom.fuse_both _ _ _ _ _ _ q755 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                             have q757 := Oom.fuse_neg _ _ _ _ _ _ q756 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q754
                             let q758 := Oom.dot (Int.ofNat 1) q37 Oom.dotZ
                             let q759 := Oom.dot (Int.negSucc 0) q35 Oom.dotZ
                             have q760 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q35 (Oom.dot (Int.ofNat 1) q36 q758)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q759)) _
                               (And.left q34) q719 q757
                             have q761 := Oom.fuse_cancel _ _ _ _ _ _ q30 q35 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q762 := Oom.fuse_both _ _ _ _ _ _ q761 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q763 := Oom.fuse_pos _ _ _ _ _ _ q762 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q760)
                             have q764 := Oom.fuse_left _ _ _ _ _ _ q18 q35 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q765 := Oom.fuse_cancel _ _ _ _ _ _ q764 (Oom.L q4) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q766 := Oom.fuse_both _ _ _ _ _ _ q765 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q767 := Oom.fuse_neg _ _ _ _ _ _ q766 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q763
                             have q768 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q4) (Oom.dot (Int.ofNat 1) q35 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q4 _ (@Oom.eq_le q4 _ rfl)) q767
                             have q769 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L q4) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q770 := Oom.fuse_both _ _ _ _ _ _ q769 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q771 := Oom.fuse_pos _ _ _ _ _ _ q770 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q768)
                             have q772 := Oom.fuse_left _ _ _ _ _ _ q18 (Oom.L q4) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q773 := Oom.fuse_cancel _ _ _ _ _ _ q772 q19 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q774 := Oom.fuse_both _ _ _ _ _ _ q773 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q775 := Oom.fuse_neg _ _ _ _ _ _ q774 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q771
                             have q776 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) (Oom.L q4) Oom.dotZ)))) _ q33 q775
                             have q777 := Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q776)
                             have q778 := Oom.fuse_neg _ _ _ _ _ _ q23 rfl rfl rfl false false q777
                             have q779 := Oom.fuse_cancel _ _ _ _ _ _ q24 q7 (Int.negSucc 3) (Int.ofNat 4) rfl
                             have q780 := Oom.fuse_cancel _ _ _ _ _ _ q779 q9 (Int.ofNat 10020) (Int.negSucc 10019) rfl
                             have q781 := Oom.fuse_cancel _ _ _ _ _ _ q780 q11 (Int.negSucc 9) (Int.ofNat 10) rfl
                             have q782 := Oom.fuse_cancel _ _ _ _ _ _ q781 q13 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q783 := Oom.fuse_cancel _ _ _ _ _ _ q782 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q784 := Oom.fuse_cancel _ _ _ _ _ _ q783 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q785 := Oom.fuse_cancel _ _ _ _ _ _ q784 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q786 := Oom.fuse_both _ _ _ _ _ _ q785 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                             let q788 := Oom.L q3
                             have q791 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.ofNat 4) (Int.negSucc 3) rfl
                             have q792 := Oom.fuse_right _ _ _ _ _ _ q791 q9 (Int.negSucc 10019) (Int.ofNat 10020) rfl
                             have q793 := Oom.fuse_right _ _ _ _ _ _ q792 q11 (Int.ofNat 10) (Int.negSucc 9) rfl
                             have q794 := Oom.fuse_right _ _ _ _ _ _ q793 q13 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q795 := Oom.fuse_right _ _ _ _ _ _ q794 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q796 := Oom.fuse_right _ _ _ _ _ _ q795 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q797 := Oom.fuse_left _ _ _ _ _ _ q796 q788 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q798 := Oom.fuse_cancel _ _ _ _ _ _ q797 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q799 := Oom.fuse_both _ _ _ _ _ _ q798 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                             let q801 := Oom.L (Nat.card ((Bool × Fin c.k) × Fin q2))
                             have q803 := fun (q800 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q788 (Oom.dot (Int.negSucc 0) q801 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ q3 (@Oom.eq_bwd _ q3
                               (@Oom.fcard _ _))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q801 q788 _ _ rfl) q800)
                             let q805 := Nat.card (Fin q2)
                             let q806 := Oom.L (Nat.card (Bool × Fin c.k) * q805)
                             let q807 := Oom.dot (Int.negSucc 0) q806 Oom.dotZ
                             have q809 := fun (q804 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q801 q807))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@Nat.card_prod _ _)))
                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q806 q801 _ q807 rfl) q804)
                             let q811 := Oom.L q805
                             let q812 := Oom.L (Nat.card (Bool × Fin c.k))
                             let q813 := Oom.dot (Int.negSucc 0) q812 Oom.dotZ
                             have q817 := fun (q810 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q806 (Oom.dot (Int.negSucc 0) q811 q813)))) (q814 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q813))
                               (q815 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q811 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q806 _ _ _
                               (@Oom.Order.step _ _ q812 q811 _ q813 rfl) rfl) q810) q814 q815
                             have q818 := Oom.fuse_left _ _ _ _ _ _ q796 q812 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q819 := Oom.fuse_left _ _ _ _ _ _ q818 q811 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q820 := Oom.fuse_cancel _ _ _ _ _ _ q819 q806 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q821 := Oom.fuse_both _ _ _ _ _ _ q820 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q822 := Oom.fuse_left _ _ _ _ _ _ q783 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q823 := Oom.fuse_left _ _ _ _ _ _ q822 q812 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q824 := Oom.fuse_cancel _ _ _ _ _ _ q823 q811 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q825 := Oom.fuse_both _ _ _ _ _ _ q824 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             let q827 := Oom.L (Nat.card Bool * Nat.card (Fin c.k))
                             let q828 := Oom.dot (Int.negSucc 0) q827 Oom.dotZ
                             have q829 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (Nat.card_prod Bool (Fin c.k)))
                             have q831 := fun (q826 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q812 q828))) => Oom.Laws.L_leRow _ _ q829 (@Oom.Order.restore _ _ _ _
                               (@Oom.Order.step _ _ q827 q812 _ q828 rfl) q826)
                             have q832 := Oom.fuse_right _ _ _ _ _ _ q6 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q833 := Oom.fuse_left _ _ _ _ _ _ q832 q827 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q834 := Oom.fuse_cancel _ _ _ _ _ _ q833 q812 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q835 := Oom.fuse_both _ _ _ _ _ _ q834 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             let q837 := Oom.L (Nat.card (Fin c.k))
                             have q841 := fun (q836 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q827 (Oom.dot (Int.negSucc 0) q837 (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ)))))
                               (q838 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) Oom.dotZ))) (q839 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                               (Int.negSucc 0) q837 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q827 _ _ _ (@Oom.Order.step _ _ _ q837 _ _ rfl) rfl) q836) q838 q839
                             have q842 := Oom.fuse_left _ _ _ _ _ _ q832 (Oom.L (Nat.card Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q843 := Oom.fuse_left _ _ _ _ _ _ q842 q837 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q844 := Oom.fuse_cancel _ _ _ _ _ _ q843 q827 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q845 := Oom.fuse_both _ _ _ _ _ _ q844 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q846 := Oom.fuse_cancel _ _ _ _ _ _ q24 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q847 := Oom.fuse_left _ _ _ _ _ _ q846 (Oom.L (Nat.card Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q848 := Oom.fuse_cancel _ _ _ _ _ _ q847 q837 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q849 := Oom.fuse_both _ _ _ _ _ _ q848 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q850 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.L (Nat.card Bool)) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q851 := Oom.fuse_both _ _ _ _ _ _ q850 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                             have q854 := fun (q852 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                               (Oom.eq_bwd _ _ Oom.card_bool)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q852)
                             have q855 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q856 := Oom.fuse_cancel _ _ _ _ _ _ q855 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q857 := Oom.fuse_both _ _ _ _ _ _ q856 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q858 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.L 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q859 := Oom.fuse_both _ _ _ _ _ _ q858 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                             have q860 := Oom.fuse_pos _ _ _ _ _ _ q859 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)))
                             have q861 := Oom.fuse_neg _ _ _ _ _ _ q857 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q860
                             have q862 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q854 q861)
                             have q863 := Oom.fuse_pos _ _ _ _ _ _ q851 rfl rfl rfl true _ Oom.miss_zero q862
                             let q865 := Oom.dot (Int.negSucc 0) q17 Oom.dotZ
                             have q866 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (Nat.card_fin c.k))
                             have q868 := fun (q864 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q837 q865))) => Oom.Laws.L_leRow _ _ q866 (@Oom.Order.restore _ _ _ _
                               (@Oom.Order.step _ _ q17 q837 _ q865 rfl) q864)
                             have q869 := Oom.fuse_pos _ _ _ _ _ _ q849 rfl rfl rfl true _ q863 (Oom.FM.Forward.toHolds _ _ q868)
                             have q870 := Oom.fuse_neg _ _ _ _ _ _ q845 rfl rfl rfl false false q869
                             let q871 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q827 q865)
                             have q872 := Oom.fuse_cancel _ _ _ _ _ _ q698 (Oom.L (Nat.card Bool)) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q873 := Oom.fuse_both _ _ _ _ _ _ q872 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q874 := Oom.fuse_pos _ _ _ _ _ _ q873 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q862
                             have q875 := Oom.FM.Forward.constImp (Oom.Miss false q871) _ q874
                             have q876 := Oom.fuse_right _ _ _ _ _ _ q24 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q877 := Oom.fuse_cancel _ _ _ _ _ _ q876 q837 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q878 := Oom.fuse_both _ _ _ _ _ _ q877 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q879 := Oom.fuse_cancel _ _ _ _ _ _ q24 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q880 := Oom.fuse_both _ _ _ _ _ _ q879 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q881 := Oom.fuse_pos _ _ _ _ _ _ q880 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q711
                             have q882 := Oom.fuse_pos _ _ _ _ _ _ q878 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q881 (Oom.FM.Forward.toHolds _ _ q868)
                             have q883 := Oom.FM.Forward.constImp (Oom.Miss false q871) _ q882
                             have q884 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q841 q870 q875 q883)
                             have q885 := Oom.fuse_cancel _ _ _ _ _ _ q846 q827 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q886 := Oom.fuse_both _ _ _ _ _ _ q885 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                             have q887 := Oom.fuse_pos _ _ _ _ _ _ q886 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q884
                             have q888 := Oom.fuse_neg _ _ _ _ _ _ q835 rfl rfl rfl false false q887
                             have q889 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q831 q888)
                             have q890 := Oom.fuse_cancel _ _ _ _ _ _ q846 q812 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q891 := Oom.fuse_both _ _ _ _ _ _ q890 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                             have q892 := Oom.fuse_pos _ _ _ _ _ _ q891 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q889
                             have q895 := fun (q893 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q811 q56))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Nat.card_fin q2))) (@Oom.Order.restore _ _ _ _
                               (@Oom.Order.step _ _ q37 q811 _ q56 rfl) q893)
                             have q898 := Oom.binary_eq _ _ (h_eq c) (Binary.pow (shield 10000) q474)
                             have q899 := Binary.pow 4 (Oom.binary_eq _ _ (s_eq c) (Binary.pow c.S q472))
                             have q900 := Binary.div (Binary.mul (Binary.pow c.h q472) q898) q899
                             have q901 := Oom.binary_eq _ _ (q_eq c) (Binary.div q473 (Binary.pow 20 q474))
                             have q902 := Binary.div (Oom.binary_eq _ _ (P_eq c) q900) q901
                             have q903 := Oom.binary_eq _ _ (T_eq c) (Binary.pow c.dT q472)
                             have q905 := fun (q896 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q37 (Oom.dot (Int.ofNat 1) q53 q73)))) (q897 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                               (Int.negSucc 0) q53 Oom.dotZ))) => Oom.Laws.L_div_exact _ _ _ rfl q902 q903 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q37 _ _ _ (@Oom.Order.step _ _ q54 q53 _ q73 rfl) rfl) q896) q897
                             have q906 := Oom.fuse_left _ _ _ _ _ _ q795 q54 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q907 := Oom.fuse_left _ _ _ _ _ _ q906 q53 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q908 := Oom.fuse_cancel _ _ _ _ _ _ q907 q37 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q909 := Oom.fuse_both _ _ _ _ _ _ q908 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q910 := Oom.fuse_left _ _ _ _ _ _ q24 q7 (Int.negSucc 3) (Int.negSucc 3) rfl
                             have q911 := Oom.fuse_left _ _ _ _ _ _ q910 q9 (Int.ofNat 10020) (Int.ofNat 10020) rfl
                             have q912 := Oom.fuse_left _ _ _ _ _ _ q911 q11 (Int.negSucc 9) (Int.negSucc 9) rfl
                             have q913 := Oom.fuse_cancel _ _ _ _ _ _ q912 q13 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q914 := Oom.fuse_left _ _ _ _ _ _ q913 q15 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q915 := Oom.fuse_left _ _ _ _ _ _ q914 q54 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q916 := Oom.fuse_cancel _ _ _ _ _ _ q915 q53 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q917 := Oom.fuse_both _ _ _ _ _ _ q916 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q921 := fun (q918 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q54 (Oom.dot (Int.ofNat 1) q70 (Oom.dot (Int.negSucc 0) q71 Oom.dotZ))))) (q919 : Oom.Miss false (Oom.dot
                               (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q70 Oom.dotZ))) => Oom.Laws.L_div_exact _ _ _ rfl (Oom.binary_eq _ _ (P_eq c) q900) q901 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q54 _ _ _
                               (@Oom.Order.step _ _ q71 q70 _ _ rfl) rfl) q918) q919
                             have q922 := Oom.fuse_right _ _ _ _ _ _ q793 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q923 := Oom.fuse_left _ _ _ _ _ _ q922 q71 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q924 := Oom.fuse_left _ _ _ _ _ _ q923 q70 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q925 := Oom.fuse_cancel _ _ _ _ _ _ q924 q54 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q926 := Oom.fuse_both _ _ _ _ _ _ q925 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q927 := Oom.fuse_both _ _ _ _ _ _ q910 q9 (Int.ofNat 10020) (Int.negSucc 19) (Int.ofNat 10000) rfl
                             have q928 := Oom.fuse_cancel _ _ _ _ _ _ q927 q11 (Int.negSucc 9) (Int.ofNat 10) rfl
                             have q929 := Oom.fuse_left _ _ _ _ _ _ q928 q15 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q930 := Oom.fuse_left _ _ _ _ _ _ q929 q71 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q931 := Oom.fuse_cancel _ _ _ _ _ _ q930 q70 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q932 := Oom.fuse_both _ _ _ _ _ _ q931 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q933 := Oom.fuse_cancel _ _ _ _ _ _ q779 q9 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                             have q934 := Oom.fuse_cancel _ _ _ _ _ _ q933 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q935 := Oom.fuse_cancel _ _ _ _ _ _ q934 q71 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q936 := Oom.fuse_both _ _ _ _ _ _ q935 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q939 := fun (q937 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q71 q102))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (P_eq c))) (@Oom.Order.restore _ _ _ _
                               (@Oom.Order.step _ _ q92 q71 _ q102 rfl) q937)
                             have q940 := Oom.fuse_right _ _ _ _ _ _ q791 q9 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                             have q941 := Oom.fuse_right _ _ _ _ _ _ q940 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q942 := Oom.fuse_left _ _ _ _ _ _ q941 q92 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q943 := Oom.fuse_cancel _ _ _ _ _ _ q942 q71 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q944 := Oom.fuse_both _ _ _ _ _ _ q943 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             let q947 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q99 Oom.dotZ)
                             have q949 := fun (q945 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q92 (Oom.dot (Int.ofNat 1) q99 q121)))) (q946 : Oom.Miss false q947) => Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul
                               (Binary.pow c.h q472) q898) q899 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q92 _ _ _ (@Oom.Order.step _ _ q100 q99 _ q121 rfl) rfl) q945) q946
                             have q950 := Oom.fuse_left _ _ _ _ _ _ q941 q100 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q951 := Oom.fuse_left _ _ _ _ _ _ q950 q99 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q952 := Oom.fuse_cancel _ _ _ _ _ _ q951 q92 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q953 := Oom.fuse_both _ _ _ _ _ _ q952 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q954 := Oom.fuse_left _ _ _ _ _ _ q779 q9 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                             have q955 := Oom.fuse_left _ _ _ _ _ _ q954 q15 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q956 := Oom.fuse_left _ _ _ _ _ _ q955 q100 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q957 := Oom.fuse_cancel _ _ _ _ _ _ q956 q99 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q958 := Oom.fuse_both _ _ _ _ _ _ q957 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q959 := Oom.fuse_cancel _ _ _ _ _ _ q24 q9 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                             have q960 := Oom.fuse_cancel _ _ _ _ _ _ q959 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q961 := Oom.fuse_cancel _ _ _ _ _ _ q960 q100 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q962 := Oom.fuse_both _ _ _ _ _ _ q961 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             let q964 := Oom.dot (Int.negSucc 0) (Oom.L q91) Oom.dotZ
                             have q968 := fun (q963 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q100 (Oom.dot (Int.negSucc 0) q119 q964)))) (q965 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q964))
                               (q966 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q119 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q100 _ _ _
                               (@Oom.Order.step _ _ _ q119 _ q964 rfl) rfl) q963) q965 q966
                             have q969 := Oom.fuse_right _ _ _ _ _ _ q6 q9 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                             have q970 := Oom.fuse_right _ _ _ _ _ _ q969 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q971 := Oom.fuse_left _ _ _ _ _ _ q970 (Oom.L q91) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q972 := Oom.fuse_left _ _ _ _ _ _ q971 q119 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q973 := Oom.fuse_cancel _ _ _ _ _ _ q972 q100 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q974 := Oom.fuse_both _ _ _ _ _ _ q973 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q975 := Oom.fuse_left _ _ _ _ _ _ q959 q15 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q976 := Oom.fuse_left _ _ _ _ _ _ q975 (Oom.L q91) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q977 := Oom.fuse_cancel _ _ _ _ _ _ q976 q119 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q978 := Oom.fuse_both _ _ _ _ _ _ q977 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q979 := Oom.fuse_cancel _ _ _ _ _ _ q24 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q980 := Oom.fuse_cancel _ _ _ _ _ _ q979 (Oom.L q91) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q981 := Oom.fuse_both _ _ _ _ _ _ q980 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q982 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q91) (Oom.dot (Int.negSucc 0) q15 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q91))
                             have q983 := Oom.fuse_pos _ _ _ _ _ _ q981 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q982
                             have q986 := fun (q984 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q119 q293))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (h_eq c))) (@Oom.Order.restore _ _ _ _
                               (@Oom.Order.step _ _ q145 q119 _ q293 rfl) q984)
                             have q987 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                             have q988 := Oom.fuse_right _ _ _ _ _ _ q141 q9 (Int.negSucc 9999) (Int.ofNat 1) rfl
                             have q989 := Oom.fuse_left _ _ _ _ _ _ q988 q143 (Int.negSucc 9999) (Int.negSucc 0) rfl
                             have q990 := Oom.fuse_cancel _ _ _ _ _ _ q989 q145 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q991 := Oom.fuse_both _ _ _ _ _ _ q990 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q992 := Oom.fuse_neg _ _ _ _ _ _ q991 rfl rfl rfl false false q575
                             have q993 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q145 (Oom.dot (Int.negSucc 9999) q143 Oom.dotZ)))) _ q987 q992
                             have q994 := Oom.fuse_cancel _ _ _ _ _ _ q959 q145 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q995 := Oom.fuse_both _ _ _ _ _ _ q994 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q996 := Oom.fuse_pos _ _ _ _ _ _ q995 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q993)
                             have q997 := Oom.fuse_left _ _ _ _ _ _ q969 q145 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q998 := Oom.fuse_cancel _ _ _ _ _ _ q997 q119 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q999 := Oom.fuse_both _ _ _ _ _ _ q998 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1000 := Oom.fuse_neg _ _ _ _ _ _ q999 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q996
                             have q1001 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q986 q1000)
                             have q1002 := Oom.fuse_pos _ _ _ _ _ _ q978 rfl rfl rfl true _ q983 q1001
                             have q1003 := Oom.fuse_neg _ _ _ _ _ _ q974 rfl rfl rfl false false q1002
                             have q1004 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                             have q1005 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                             have q1006 := Oom.fuse_right _ _ _ _ _ _ q1004 q7 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q1005
                             have q1007 := Oom.fuse_cancel _ _ _ _ _ _ q1006 q9 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1008 := Oom.fuse_both _ _ _ _ _ _ q1007 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1009 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                             have q1010 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                             have q1011 := Oom.fuse_right _ _ _ _ _ _ q1009 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                               (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q1010
                             have q1012 := Oom.fuse_cancel _ _ _ _ _ _ q1011 q7 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1013 := Oom.fuse_both _ _ _ _ _ _ q1012 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1014 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                             have q1015 := Oom.fuse_cancel _ _ _ _ _ _ q1014 (Oom.V c.M)
                               (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1016 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             have q1017 := Oom.fuse_both _ _ _ _ _ _ q1015 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1016
                             have q1018 := Oom.fuse_pos _ _ _ _ _ _ q1017 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q184
                             have q1019 := Oom.fuse_pos _ _ _ _ _ _ q1013 rfl rfl rfl false _ q1018 q273
                             have q1020 := Oom.fuse_pos _ _ _ _ _ _ q1008 rfl rfl rfl false _ q1019 q288
                             have q1021 := Oom.fuse_right _ _ _ _ _ _ q314 q9 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                             have q1022 := Oom.fuse_cancel _ _ _ _ _ _ q1021 q11 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1023 := Oom.fuse_both _ _ _ _ _ _ q1022 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1024 := Oom.fuse_pos _ _ _ _ _ _ q1023 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1020 q348
                             have q1025 := Oom.fuse_right _ _ _ _ _ _ q309 q11 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                             have q1026 := Oom.fuse_cancel _ _ _ _ _ _ q1025 q13 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                             have q1027 := Oom.fuse_both _ _ _ _ _ _ q1026 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1028 := Oom.fuse_pos _ _ _ _ _ _ q1027 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1024 q363
                             have q1029 := Oom.fuse_right _ _ _ _ _ _ q24 q13 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                             have q1030 := Oom.fuse_cancel _ _ _ _ _ _ q1029 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1031 := Oom.fuse_both _ _ _ _ _ _ q1030 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1032 := Oom.fuse_pos _ _ _ _ _ _ q1031 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1028 q378
                             have q1033 := Oom.fuse_right _ _ _ _ _ _ q24 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1034 := Oom.fuse_cancel _ _ _ _ _ _ q1033 (Oom.L q91) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1035 := Oom.fuse_both _ _ _ _ _ _ q1034 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q1036 := Oom.fuse_pos _ _ _ _ _ _ q1035 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1032 q982
                             let q1037 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q100 (Oom.dot (Int.negSucc 0) q15 (Oom.dot (Int.negSucc 9999) q9 Oom.dotZ)))
                             have q1038 := Oom.FM.Forward.constImp (Oom.Miss false q1037) _ q1036
                             have q1039 := Oom.fuse_right _ _ _ _ _ _ q24 q9 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                             have q1040 := Oom.fuse_cancel _ _ _ _ _ _ q1039 q119 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1041 := Oom.fuse_both _ _ _ _ _ _ q1040 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q1042 := Oom.fuse_pos _ _ _ _ _ _ q188 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q184
                             have q1043 := Oom.fuse_pos _ _ _ _ _ _ q171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1042 q273
                             have q1044 := Oom.fuse_pos _ _ _ _ _ _ q167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1043 q288
                             have q1045 := Oom.fuse_pos _ _ _ _ _ _ q1041 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1044 q1001
                             have q1046 := Oom.FM.Forward.constImp (Oom.Miss false q1037) _ q1045
                             have q1047 := Oom.FM.Forward.lift3 _ _ _ _ q968 q1003 q1038 q1046
                             have q1048 := Oom.fuse_pos _ _ _ _ _ _ q962 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1047)
                             have q1049 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                             have q1050 := Oom.fuse_right _ _ _ _ _ _ q386 q7 (Int.ofNat 4) (Int.negSucc 0) rfl
                             have q1051 := Oom.fuse_left _ _ _ _ _ _ q1050 (Oom.L c.s) (Int.ofNat 4) (Int.ofNat 1) rfl
                             have q1052 := Oom.fuse_cancel _ _ _ _ _ _ q1051 q99 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1053 := Oom.fuse_both _ _ _ _ _ _ q1052 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1054 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1055 := Oom.fuse_left _ _ _ _ _ _ q1054 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1056 := Oom.fuse_cancel _ _ _ _ _ _ q1055 (Oom.L c.s) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1057 := Oom.fuse_both _ _ _ _ _ _ q1056 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1058 := Oom.fuse_cancel _ _ _ _ _ _ q24 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1059 := Oom.fuse_cancel _ _ _ _ _ _ q1058 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1060 := Oom.fuse_both _ _ _ _ _ _ q1059 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q1061 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
                             have q1062 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) (Oom.dot (Int.ofNat 1) q7 Oom.dotZ)) :) q1061
                             have q1063 := Oom.fuse_pos _ _ _ _ _ _ q1060 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1062
                             have q1064 := Oom.fuse_neg _ _ _ _ _ _ q1057 rfl rfl rfl false false q1063
                             have q1065 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.s) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _
                               (Oom.eq_le _ _ (s_eq c))) q1064
                             have q1066 := Oom.fuse_cancel _ _ _ _ _ _ q1058 (Oom.L c.s) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1067 := Oom.fuse_both _ _ _ _ _ _ q1066 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q1068 := Oom.fuse_pos _ _ _ _ _ _ q1067 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1065)
                             have q1069 := Oom.fuse_neg _ _ _ _ _ _ q1053 rfl rfl rfl false false q1068
                             have q1070 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
                             have q1071 := Oom.fuse_right _ _ _ _ _ _ q1070 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                               (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                             have q1072 := Oom.fuse_cancel _ _ _ _ _ _ q1071 q7 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1073 := Oom.fuse_both _ _ _ _ _ _ q1072 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1074 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000)
                               (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                             have q1075 := Oom.fuse_cancel _ _ _ _ _ _ q1074 (Oom.V c.M) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1076 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             have q1077 := Oom.fuse_both _ _ _ _ _ _ q1075 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1076
                             have q1078 := Oom.fuse_pos _ _ _ _ _ _ q1077 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q184
                             have q1079 := Oom.fuse_pos _ _ _ _ _ _ q1073 rfl rfl rfl true _ q1078 q273
                             have q1080 := Oom.fuse_cancel _ _ _ _ _ _ q791 q99 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1081 := Oom.fuse_both _ _ _ _ _ _ q1080 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q1082 := Oom.fuse_neg _ _ _ _ _ _ q1081 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1079
                             have q1083 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q99 (Oom.dot (Int.ofNat 4) (Oom.L c.s) Oom.dotZ)))) (Oom.Miss false q947) _ q1049 q1069 q1082
                             have q1084 := Oom.fuse_pos _ _ _ _ _ _ q958 rfl rfl rfl true _ q1048 (Oom.FM.Forward.toHolds _ _ q1083)
                             have q1085 := Oom.fuse_neg _ _ _ _ _ _ q953 rfl rfl rfl false false q1084
                             have q1086 := Oom.fuse_right _ _ _ _ _ _ q24 q7 (Int.negSucc 3) (Int.negSucc 3) rfl
                             have q1087 := Oom.fuse_cancel _ _ _ _ _ _ q1086 q99 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1088 := Oom.fuse_both _ _ _ _ _ _ q1087 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q1089 := Oom.fuse_pos _ _ _ _ _ _ q1077 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q184
                             have q1090 := Oom.fuse_pos _ _ _ _ _ _ q1073 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1089 q273
                             have q1091 := Oom.fuse_pos _ _ _ _ _ _ q1088 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1090 (Oom.FM.Forward.toHolds _ _ q410)
                             have q1092 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q92 (Oom.dot (Int.negSucc 0) q15 (Oom.dot (Int.negSucc 9999) q9 (Oom.dot
                               (Int.ofNat 4) q7 Oom.dotZ)))))) _ q1091
                             have q1093 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q949 q1085 q1092)
                             have q1094 := Oom.fuse_cancel _ _ _ _ _ _ q934 q92 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1095 := Oom.fuse_both _ _ _ _ _ _ q1094 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1096 := Oom.fuse_pos _ _ _ _ _ _ q1095 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1093
                             have q1097 := Oom.fuse_neg _ _ _ _ _ _ q944 rfl rfl rfl false false q1096
                             have q1098 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q939 q1097)
                             have q1099 := Oom.fuse_pos _ _ _ _ _ _ q936 rfl rfl rfl true _ Oom.miss_zero q1098
                             have q1100 := Oom.fuse_right _ _ _ _ _ _ q6 q9 (Int.negSucc 19) (Int.ofNat 20) rfl
                             have q1101 := Oom.fuse_right _ _ _ _ _ _ q1100 q11 (Int.ofNat 10) (Int.negSucc 9) rfl
                             have q1102 := Oom.fuse_left _ _ _ _ _ _ q1101 q455 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1103 := Oom.fuse_cancel _ _ _ _ _ _ q1102 q70 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1104 := Oom.fuse_both _ _ _ _ _ _ q1103 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q1105 := Oom.fuse_cancel _ _ _ _ _ _ q24 q9 (Int.ofNat 20) (Int.negSucc 19) rfl
                             have q1106 := Oom.fuse_cancel _ _ _ _ _ _ q1105 q11 (Int.negSucc 9) (Int.ofNat 10) rfl
                             have q1107 := Oom.fuse_cancel _ _ _ _ _ _ q1106 q455 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1108 := Oom.fuse_both _ _ _ _ _ _ q1107 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1111 := Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.H / c.p ^ 20 :))
                             have q1113 := fun (q1109 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q455 (Oom.dot (Int.negSucc 0) q469 (Oom.dot (Int.ofNat 1) (Oom.L c.H) Oom.dotZ))))) (q1110 : Oom.Miss false
                               (Oom.dot (Int.negSucc 0) Oom.dotU q456)) => And.left q1111 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q455 _ _ _ (@Oom.Order.step _ _ _ q469 _ _ rfl) rfl) q1109) q1110
                             have q1114 := Oom.fuse_left _ _ _ _ _ _ q1101 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1115 := Oom.fuse_left _ _ _ _ _ _ q1114 q469 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1116 := Oom.fuse_cancel _ _ _ _ _ _ q1115 q455 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1117 := Oom.fuse_both _ _ _ _ _ _ q1116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1118 := Oom.fuse_left _ _ _ _ _ _ q1105 q11 (Int.negSucc 9) (Int.negSucc 9) rfl
                             have q1119 := Oom.fuse_left _ _ _ _ _ _ q1118 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1120 := Oom.fuse_cancel _ _ _ _ _ _ q1119 q469 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1121 := Oom.fuse_both _ _ _ _ _ _ q1120 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1122 := Oom.fuse_right _ _ _ _ _ _ q6 q11 (Int.ofNat 10) (Int.negSucc 9) rfl
                             have q1123 := Oom.fuse_left _ _ _ _ _ _ q1122 q486 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1124 := Oom.fuse_cancel _ _ _ _ _ _ q1123 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1125 := Oom.fuse_both _ _ _ _ _ _ q1124 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1126 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dH :))
                             have q1127 := Oom.fuse_cancel _ _ _ _ _ _ q24 q11 (Int.negSucc 9) (Int.ofNat 10) rfl
                             have q1128 := Oom.fuse_cancel _ _ _ _ _ _ q1127 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1129 := Oom.fuse_both _ _ _ _ _ _ q1128 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q1130 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                             have q1131 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) (Oom.dot (Int.ofNat 10) q11 Oom.dotZ))) q1130
                             have q1132 := Oom.fuse_pos _ _ _ _ _ _ q1129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1131
                             have q1133 := Oom.fuse_left _ _ _ _ _ _ q1122 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1134 := Oom.fuse_cancel _ _ _ _ _ _ q1133 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1135 := Oom.fuse_both _ _ _ _ _ _ q1134 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1136 := Oom.fuse_neg _ _ _ _ _ _ q1135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1132
                             have q1137 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V c.dH) (Oom.dot (Int.ofNat 1) (Oom.V (10 * c.dJ)) Oom.dotZ)))) _ (Oom.Laws.V_le _ _
                               (Oom.eq_le _ _ (dH_eq c))) q1136
                             have q1138 := Oom.fuse_cancel _ _ _ _ _ _ q1127 (Oom.V c.dH) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1139 := Oom.fuse_both _ _ _ _ _ _ q1138 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q1140 := Oom.fuse_pos _ _ _ _ _ _ q1139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1137)
                             have q1141 := Oom.fuse_left _ _ _ _ _ _ q1122 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1142 := Oom.fuse_cancel _ _ _ _ _ _ q1141 q486 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1143 := Oom.fuse_both _ _ _ _ _ _ q1142 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1144 := Oom.fuse_neg _ _ _ _ _ _ q1143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1140
                             have q1145 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q486 (Oom.dot (Int.ofNat 1) (Oom.V c.dH) Oom.dotZ)))) _ q1126 q1144
                             have q1146 := Oom.fuse_cancel _ _ _ _ _ _ q1127 q486 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1147 := Oom.fuse_both _ _ _ _ _ _ q1146 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q1148 := Oom.fuse_pos _ _ _ _ _ _ q1147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1145)
                             have q1149 := Oom.fuse_neg _ _ _ _ _ _ q1125 rfl rfl rfl false false q1148
                             have q1150 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.H) (Oom.dot (Int.ofNat 1) q486 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                               (H_eq c))) q1149
                             have q1151 := Oom.fuse_cancel _ _ _ _ _ _ q1127 (Oom.L c.H) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1152 := Oom.fuse_both _ _ _ _ _ _ q1151 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q1153 := Oom.fuse_pos _ _ _ _ _ _ q1152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1150)
                             have q1154 := Oom.fuse_pos _ _ _ _ _ _ q1121 rfl rfl rfl true _ q1153 (Oom.FM.Forward.toHolds _ _ q577)
                             have q1155 := Oom.fuse_neg _ _ _ _ _ _ q1117 rfl rfl rfl false false q1154
                             have q1156 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
                             have q1157 := Oom.fuse_both _ _ _ _ _ _ q1156 q9 (Int.ofNat 20) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999979) rfl
                             have q1158 := Oom.fuse_cancel _ _ _ _ _ _ q1157 q11 (Int.negSucc 9) (Int.ofNat 1) rfl
                             have q1159 := Oom.fuse_both _ _ _ _ _ _ q1158 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1160 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980) (Int.ofNat 1)
                             have q1161 := Oom.fuse_right _ _ _ _ _ _ q1160 q7 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999979999999999999999999) rfl
                             have q1162 := Oom.fuse_cancel _ _ _ _ _ _ q1161 q9 (Int.negSucc 9999999999999999979) (Int.ofNat 1) rfl
                             have q1163 := Oom.fuse_both _ _ _ _ _ _ q1162 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1164 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980000000000000000000) (Int.ofNat 1)
                             have q1165 := Oom.fuse_right _ _ _ _ _ _ q1164 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                               (Int.negSucc 9999999999999999979999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                             have q1166 := Oom.fuse_cancel _ _ _ _ _ _ q1165 q7 (Int.negSucc 9999999999999999979999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1167 := Oom.fuse_both _ _ _ _ _ _ q1166 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1168 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               (Int.ofNat 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                             have q1169 := Oom.fuse_cancel _ _ _ _ _ _ q1168 (Oom.V c.M) (Int.negSucc 9999999999999999979999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                               (Int.ofNat 0))
                             have q1170 := @Eq.refl ℤ (Int.negSucc 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             have q1171 := Oom.fuse_both _ _ _ _ _ _ q1169 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1170
                             have q1172 := Oom.fuse_pos _ _ _ _ _ _ q1171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q184
                             have q1173 := Oom.fuse_pos _ _ _ _ _ _ q1167 rfl rfl rfl true _ q1172 q273
                             have q1174 := Oom.fuse_pos _ _ _ _ _ _ q1163 rfl rfl rfl true _ q1173 q288
                             have q1175 := Oom.fuse_pos _ _ _ _ _ _ q1159 rfl rfl rfl true _ q1174 q348
                             have q1176 := Oom.fuse_cancel _ _ _ _ _ _ q1101 q455 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1177 := Oom.fuse_both _ _ _ _ _ _ q1176 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1178 := Oom.fuse_neg _ _ _ _ _ _ q1177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1175
                             have q1179 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1113 q1155 q1178)
                             have q1180 := Oom.fuse_pos _ _ _ _ _ _ q1108 rfl rfl rfl true _ Oom.miss_zero q1179
                             have q1181 := Oom.fuse_neg _ _ _ _ _ _ q1104 rfl rfl rfl false false q1180
                             have q1182 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q70 (Oom.dot (Int.ofNat 1) q455 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (q_eq c))) q1181
                             have q1183 := Oom.fuse_pos _ _ _ _ _ _ q932 rfl rfl rfl true _ q1099 (Oom.FM.Forward.toHolds _ _ q1182)
                             have q1184 := Oom.fuse_neg _ _ _ _ _ _ q926 rfl rfl rfl false false q1183
                             have q1185 := Oom.fuse_right _ _ _ _ _ _ q24 q9 (Int.ofNat 20) (Int.ofNat 20) rfl
                             have q1186 := Oom.fuse_right _ _ _ _ _ _ q1185 q11 (Int.negSucc 9) (Int.negSucc 9) rfl
                             have q1187 := Oom.fuse_cancel _ _ _ _ _ _ q1186 q70 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1188 := Oom.fuse_both _ _ _ _ _ _ q1187 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1189 := Oom.fuse_pos _ _ _ _ _ _ q1171 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q184
                             have q1190 := Oom.fuse_pos _ _ _ _ _ _ q1167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1189 q273
                             have q1191 := Oom.fuse_pos _ _ _ _ _ _ q1163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1190 q288
                             have q1192 := Oom.fuse_pos _ _ _ _ _ _ q1159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1191 q348
                             have q1193 := Oom.fuse_pos _ _ _ _ _ _ q1188 rfl rfl rfl false _ q1192 q586
                             let q1194 := Oom.dot (Int.ofNat 10) q11 (Oom.dot (Int.negSucc 10019) q9 (Oom.dot (Int.ofNat 4) q7 Oom.dotZ))
                             have q1195 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q54 (Oom.dot (Int.negSucc 0) q15 q1194)))) _ q1193
                             have q1196 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q921 q1184 q1195)
                             have q1197 := Oom.fuse_cancel _ _ _ _ _ _ q781 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1198 := Oom.fuse_cancel _ _ _ _ _ _ q1197 q54 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1199 := Oom.fuse_both _ _ _ _ _ _ q1198 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1200 := Oom.fuse_pos _ _ _ _ _ _ q1199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1196
                             have q1201 := Oom.fuse_right _ _ _ _ _ _ q6 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1202 := Oom.fuse_left _ _ _ _ _ _ q1201 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1203 := Oom.fuse_cancel _ _ _ _ _ _ q1202 q53 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1204 := Oom.fuse_both _ _ _ _ _ _ q1203 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1205 := Oom.fuse_cancel _ _ _ _ _ _ q24 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1206 := Oom.fuse_cancel _ _ _ _ _ _ q1205 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1207 := Oom.fuse_both _ _ _ _ _ _ q1206 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q1208 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                             have q1209 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.ofNat 1) q13 Oom.dotZ)) :) q1208
                             have q1210 := Oom.fuse_pos _ _ _ _ _ _ q1207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1209
                             have q1211 := Oom.fuse_neg _ _ _ _ _ _ q1204 rfl rfl rfl false false q1210
                             have q1212 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q53 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                               (T_eq c))) q1211
                             have q1213 := Oom.fuse_pos _ _ _ _ _ _ q917 rfl rfl rfl true _ q1200 (Oom.FM.Forward.toHolds _ _ q1212)
                             have q1214 := Oom.fuse_neg _ _ _ _ _ _ q909 rfl rfl rfl false false q1213
                             have q1215 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                             have q1216 := Oom.fuse_cancel _ _ _ _ _ _ q1215 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                               (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1217 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             have q1218 := Oom.fuse_both _ _ _ _ _ _ q1216 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1217
                             have q1219 := Oom.fuse_pos _ _ _ _ _ _ q1218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q184
                             have q1220 := Oom.fuse_right _ _ _ _ _ _ q1004 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                               (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                             have q1221 := Oom.fuse_cancel _ _ _ _ _ _ q1220 q7 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1222 := Oom.fuse_both _ _ _ _ _ _ q1221 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1223 := Oom.fuse_pos _ _ _ _ _ _ q1222 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1219 q273
                             have q1224 := Oom.fuse_right _ _ _ _ _ _ q314 q7 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                             have q1225 := Oom.fuse_cancel _ _ _ _ _ _ q1224 q9 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1226 := Oom.fuse_both _ _ _ _ _ _ q1225 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1227 := Oom.fuse_pos _ _ _ _ _ _ q1226 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1223 q288
                             have q1228 := Oom.fuse_right _ _ _ _ _ _ q309 q9 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                             have q1229 := Oom.fuse_cancel _ _ _ _ _ _ q1228 q11 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                             have q1230 := Oom.fuse_both _ _ _ _ _ _ q1229 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1231 := Oom.fuse_pos _ _ _ _ _ _ q1230 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1227 q348
                             have q1232 := Oom.fuse_right _ _ _ _ _ _ q24 q11 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                             have q1233 := Oom.fuse_cancel _ _ _ _ _ _ q1232 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1234 := Oom.fuse_both _ _ _ _ _ _ q1233 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1235 := Oom.fuse_pos _ _ _ _ _ _ q1234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1231 q363
                             have q1236 := Oom.fuse_right _ _ _ _ _ _ q24 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1237 := Oom.fuse_cancel _ _ _ _ _ _ q1236 q53 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1238 := Oom.fuse_both _ _ _ _ _ _ q1237 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q1239 := Oom.fuse_pos _ _ _ _ _ _ q1238 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1235 q643
                             let q1240 := Oom.dot (Int.negSucc 0) q15 (Oom.dot (Int.ofNat 1) q13 q1194)
                             have q1241 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q37 q1240))) _ q1239
                             have q1242 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q905 q1214 q1241)
                             have q1243 := Oom.fuse_cancel _ _ _ _ _ _ q783 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1244 := Oom.fuse_both _ _ _ _ _ _ q1243 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1245 := Oom.fuse_pos _ _ _ _ _ _ q1244 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1242
                             have q1246 := Oom.fuse_left _ _ _ _ _ _ q795 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1247 := Oom.fuse_cancel _ _ _ _ _ _ q1246 q811 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1248 := Oom.fuse_both _ _ _ _ _ _ q1247 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1249 := Oom.fuse_neg _ _ _ _ _ _ q1248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1245
                             have q1250 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q895 q1249)
                             have q1251 := Oom.fuse_pos _ _ _ _ _ _ q825 rfl rfl rfl true _ q892 q1250
                             have q1252 := Oom.fuse_neg _ _ _ _ _ _ q821 rfl rfl rfl false false q1251
                             let q1253 := Oom.dot (Int.negSucc 0) q17 q1240
                             let q1254 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q806 q1253)
                             have q1255 := Oom.fuse_cancel _ _ _ _ _ _ q876 q812 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1256 := Oom.fuse_both _ _ _ _ _ _ q1255 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
                             have q1257 := Oom.fuse_pos _ _ _ _ _ _ q700 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q711
                             have q1258 := Oom.fuse_pos _ _ _ _ _ _ q1256 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1257 q889
                             have q1259 := Oom.FM.Forward.constImp (Oom.Miss false q1254) _ q1258
                             have q1260 := Oom.fuse_right _ _ _ _ _ _ q24 q7 (Int.ofNat 4) (Int.ofNat 4) rfl
                             have q1261 := Oom.fuse_right _ _ _ _ _ _ q1260 q9 (Int.negSucc 10019) (Int.negSucc 10019) rfl
                             have q1262 := Oom.fuse_right _ _ _ _ _ _ q1261 q11 (Int.ofNat 10) (Int.ofNat 10) rfl
                             have q1263 := Oom.fuse_right _ _ _ _ _ _ q1262 q13 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q1264 := Oom.fuse_right _ _ _ _ _ _ q1263 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1265 := Oom.fuse_cancel _ _ _ _ _ _ q1264 q811 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1266 := Oom.fuse_both _ _ _ _ _ _ q1265 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q1267 := Oom.fuse_pos _ _ _ _ _ _ q670 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q184
                             have q1268 := Oom.fuse_pos _ _ _ _ _ _ q666 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1267 q273
                             have q1269 := Oom.fuse_pos _ _ _ _ _ _ q661 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1268 q288
                             have q1270 := Oom.fuse_pos _ _ _ _ _ _ q656 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1269 q348
                             have q1271 := Oom.fuse_pos _ _ _ _ _ _ q651 rfl rfl rfl false _ q1270 q363
                             have q1272 := Oom.fuse_pos _ _ _ _ _ _ q678 rfl rfl rfl false _ q1271 q378
                             have q1273 := Oom.fuse_pos _ _ _ _ _ _ q1266 rfl rfl rfl false _ q1272 q1250
                             have q1274 := Oom.FM.Forward.constImp (Oom.Miss false q1254) _ q1273
                             have q1275 := Oom.FM.Forward.lift3 _ _ _ _ q817 q1252 q1259 q1274
                             have q1276 := Oom.fuse_cancel _ _ _ _ _ _ q784 q806 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1277 := Oom.fuse_both _ _ _ _ _ _ q1276 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1278 := Oom.fuse_pos _ _ _ _ _ _ q1277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1275)
                             have q1279 := Oom.fuse_left _ _ _ _ _ _ q796 q806 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1280 := Oom.fuse_cancel _ _ _ _ _ _ q1279 q801 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1281 := Oom.fuse_both _ _ _ _ _ _ q1280 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q1282 := Oom.fuse_neg _ _ _ _ _ _ q1281 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1278
                             have q1283 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q809 q1282)
                             have q1284 := Oom.fuse_cancel _ _ _ _ _ _ q784 q801 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1285 := Oom.fuse_both _ _ _ _ _ _ q1284 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1286 := Oom.fuse_pos _ _ _ _ _ _ q1285 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1283
                             have q1287 := Oom.fuse_left _ _ _ _ _ _ q796 q801 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1288 := Oom.fuse_cancel _ _ _ _ _ _ q1287 q788 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1289 := Oom.fuse_both _ _ _ _ _ _ q1288 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q1290 := Oom.fuse_neg _ _ _ _ _ _ q1289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1286
                             have q1291 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q803 q1290)
                             have q1292 := Oom.fuse_cancel _ _ _ _ _ _ q784 q788 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1293 := Oom.fuse_both _ _ _ _ _ _ q1292 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1294 := Oom.fuse_pos _ _ _ _ _ _ q1293 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1291
                             have q1295 := Oom.fuse_neg _ _ _ _ _ _ q799 rfl rfl rfl true true q1294
                             have q1299 := fun (q1 : Nat.lt q3 (Fintype.card (Fin q4))) => have q790 := (fun (q787 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q21 (Oom.dot (Int.negSucc 0) q788 Oom.dotZ)))) =>
                               And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q788 q21 _ _ rfl) q787) :); have q1296 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q790 q1295) :);
                               have q1297 := (Oom.fuse_pos _ _ _ _ _ _ q786 rfl rfl rfl false _ Oom.miss_zero q1296 :);
                               (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q21 (Oom.dot (Int.ofNat 1) q19 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q5) q778 q1297 :)
                             have q1304 := fun (q1301 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q806 (Oom.dot (Int.ofNat 1) q811 (Oom.dot (Int.ofNat 1) q812 Oom.dotZ))))) (q1302 : Oom.Miss false (Oom.dot
                               (Int.negSucc 0) Oom.dotU q807)) => And.left (@Oom.Laws.L_mulRow_up _ q805 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q806 _ _ _ (@Oom.Order.step _ _ q812 q811 _ _ rfl) rfl) q1301) q1302
                             have q1305 := Oom.fuse_left _ _ _ _ _ _ q18 q812 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1306 := Oom.fuse_left _ _ _ _ _ _ q1305 q811 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q1307 := Oom.fuse_cancel _ _ _ _ _ _ q1306 q806 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1308 := Oom.fuse_both _ _ _ _ _ _ q1307 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1309 := Oom.fuse_left _ _ _ _ _ _ q29 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1310 := Oom.fuse_left _ _ _ _ _ _ q1309 q812 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q1311 := Oom.fuse_cancel _ _ _ _ _ _ q1310 q811 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1312 := Oom.fuse_both _ _ _ _ _ _ q1311 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1313 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_prod Bool (Fin c.k)))
                             have q1316 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card Bool * Nat.card (Fin c.k)))
                             have q1318 := fun (q1314 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q827 (Oom.dot (Int.ofNat 1) q837 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)))))
                               (q1315 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q828)) => And.left q1316 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q827 _ _ _ (@Oom.Order.step _ _ _ q837 _ _ rfl) rfl) q1314) q1315
                             have q1319 := Oom.fuse_left _ _ _ _ _ _ q713 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1320 := Oom.fuse_left _ _ _ _ _ _ q1319 q837 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1321 := Oom.fuse_cancel _ _ _ _ _ _ q1320 q827 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1322 := Oom.fuse_both _ _ _ _ _ _ q1321 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1323 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1324 := Oom.fuse_both _ _ _ _ _ _ q1323 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                             have q1325 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ Oom.card_bool)
                             have q1326 := Oom.fuse_cancel _ _ _ _ _ _ q693 (Oom.L (Nat.card Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1327 := Oom.fuse_both _ _ _ _ _ _ q1326 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1328 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1329 := Oom.fuse_both _ _ _ _ _ _ q1328 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                             have q1330 := Oom.fuse_pos _ _ _ _ _ _ q1329 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)))
                             have q1331 := Oom.fuse_neg _ _ _ _ _ _ q1327 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1330
                             have q1332 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ q1325 q1331
                             have q1333 := Oom.fuse_pos _ _ _ _ _ _ q1324 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1332)
                             have q1334 := Oom.fuse_left _ _ _ _ _ _ q879 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1335 := Oom.fuse_cancel _ _ _ _ _ _ q1334 q837 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1336 := Oom.fuse_both _ _ _ _ _ _ q1335 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1337 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin c.k))
                             have q1338 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q837 (Oom.dot (Int.ofNat 1) q17 Oom.dotZ))) q1337
                             have q1339 := Oom.fuse_pos _ _ _ _ _ _ q1336 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1333 q1338
                             have q1340 := Oom.fuse_neg _ _ _ _ _ _ q1322 rfl rfl rfl false false q1339
                             have q1341 := Oom.FM.Forward.lift2 _ _ _ q1318 q1340 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q828 _ q865 (@Oom.fuse_cancel _ _ _ _ _ q865 q713 q827 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                               (Int.negSucc 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q712)
                             have q1342 := Oom.fuse_cancel _ _ _ _ _ _ q879 q827 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1343 := Oom.fuse_both _ _ _ _ _ _ q1342 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                             have q1344 := Oom.fuse_pos _ _ _ _ _ _ q1343 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1341)
                             have q1345 := Oom.fuse_left _ _ _ _ _ _ q713 q827 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1346 := Oom.fuse_cancel _ _ _ _ _ _ q1345 q812 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1347 := Oom.fuse_both _ _ _ _ _ _ q1346 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1348 := Oom.fuse_neg _ _ _ _ _ _ q1347 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1344
                             have q1349 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q812 (Oom.dot (Int.ofNat 1) q827 Oom.dotZ)))) _ q1313 q1348
                             have q1350 := Oom.fuse_cancel _ _ _ _ _ _ q879 q812 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1351 := Oom.fuse_both _ _ _ _ _ _ q1350 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                             have q1352 := Oom.fuse_pos _ _ _ _ _ _ q1351 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1349)
                             have q1353 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q2))
                             have q1354 := Oom.fuse_cancel _ _ _ _ _ _ q38 q811 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1355 := Oom.fuse_both _ _ _ _ _ _ q1354 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1356 := Oom.fuse_neg _ _ _ _ _ _ q1355 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q686
                             have q1357 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q811 q758))) _ q1353 q1356
                             have q1358 := Oom.fuse_pos _ _ _ _ _ _ q1312 rfl rfl rfl true _ q1352 (Oom.FM.Forward.toHolds _ _ q1357)
                             have q1359 := Oom.fuse_neg _ _ _ _ _ _ q1308 rfl rfl rfl false false q1358
                             have q1360 := Oom.FM.Forward.lift2 _ _ _ q1304 q1359 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q807 _ q1253 (@Oom.fuse_cancel _ _ _ _ _ q1253 q18 q806 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                               (Int.negSucc 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q754)
                             have q1361 := Oom.fuse_cancel _ _ _ _ _ _ q30 q806 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1362 := Oom.fuse_both _ _ _ _ _ _ q1361 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1363 := Oom.fuse_pos _ _ _ _ _ _ q1362 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1360)
                             have q1364 := Oom.fuse_left _ _ _ _ _ _ q18 q806 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1365 := Oom.fuse_cancel _ _ _ _ _ _ q1364 q801 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1366 := Oom.fuse_both _ _ _ _ _ _ q1365 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1367 := Oom.fuse_neg _ _ _ _ _ _ q1366 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1363
                             have q1368 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q801 (Oom.dot (Int.ofNat 1) q806 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                               (@Nat.card_prod _ _))) q1367
                             have q1369 := Oom.fuse_cancel _ _ _ _ _ _ q30 q801 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1370 := Oom.fuse_both _ _ _ _ _ _ q1369 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1371 := Oom.fuse_pos _ _ _ _ _ _ q1370 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1368)
                             have q1372 := Oom.fuse_left _ _ _ _ _ _ q18 q801 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1373 := Oom.fuse_cancel _ _ _ _ _ _ q1372 q788 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1374 := Oom.fuse_both _ _ _ _ _ _ q1373 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1375 := Oom.fuse_neg _ _ _ _ _ _ q1374 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1371
                             have q1380 := Oom.eq_bwd _ _ (@Oom.fcard (Fin q4) (Fin.fintype q4))
                             have q1382 := fun (q1379 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q21 (Oom.dot (Int.negSucc 0) q19 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1380)
                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q19 q21 _ _ rfl) q1379)
                             have q1385 := fun (q1383 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.negSucc 0) (Oom.L q4) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                               (Nat.card_fin q4))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q19 _ _ rfl) q1383)
                             have q1388 := fun (q1386 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q4) q759))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ q4 (@Eq.refl ℕ (2 * c.k * q2)))
                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q35 _ _ q759 rfl) q1386)
                             have q1389 := Oom.fuse_right _ _ _ _ _ _ q1246 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1390 := Oom.fuse_left _ _ _ _ _ _ q1389 q36 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1391 := Oom.fuse_cancel _ _ _ _ _ _ q1390 q35 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1392 := Oom.fuse_both _ _ _ _ _ _ q1391 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q1393 := Oom.fuse_left _ _ _ _ _ _ q912 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1394 := Oom.fuse_left _ _ _ _ _ _ q1393 q15 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q1395 := Oom.fuse_left _ _ _ _ _ _ q1394 q37 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q1396 := Oom.fuse_cancel _ _ _ _ _ _ q1395 q17 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1397 := Oom.fuse_cancel _ _ _ _ _ _ q1396 q36 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1398 := Oom.fuse_both _ _ _ _ _ _ q1397 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                             have q1403 := fun (q1399 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q36 (Oom.dot (Int.negSucc 0) q17 (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))))) (q1400 : Oom.Miss false (Oom.dot
                               (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) (q1401 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q865)) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
                               (@Oom.Order.ins _ q36 _ _ _ (@Oom.Order.step _ _ _ q17 _ _ rfl) rfl) q1399) q1400 q1401
                             have q1404 := Oom.fuse_cancel _ _ _ _ _ _ q855 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1405 := Oom.fuse_cancel _ _ _ _ _ _ q1404 q36 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1406 := Oom.fuse_both _ _ _ _ _ _ q1405 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q1407 := Oom.fuse_neg _ _ _ _ _ _ q1406 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q860
                             let q1408 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q36 q865)
                             have q1409 := Oom.fuse_cancel _ _ _ _ _ _ q698 (Oom.L 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1410 := Oom.fuse_both _ _ _ _ _ _ q1409 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1411 := Oom.fuse_pos _ _ _ _ _ _ q1410 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)))
                             have q1412 := Oom.FM.Forward.constImp (Oom.Miss false q1408) _ q1411
                             have q1413 := Oom.FM.Forward.lift3 _ _ _ _ q1403 q1407 q1412 (@Oom.FM.Forward.constImp _ _ q881)
                             have q1414 := Oom.fuse_pos _ _ _ _ _ _ q1398 rfl rfl rfl true _ q1245 (Oom.FM.Forward.toHolds _ _ q1413)
                             have q1415 := Oom.fuse_neg _ _ _ _ _ _ q1392 rfl rfl rfl false false q1414
                             let q1416 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q35 q1253)
                             have q1417 := Oom.fuse_cancel _ _ _ _ _ _ q876 q36 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1418 := Oom.fuse_both _ _ _ _ _ _ q1417 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
                             have q1419 := Oom.fuse_pos _ _ _ _ _ _ q1418 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1257 (Oom.FM.Forward.toHolds _ _ q1413)
                             have q1420 := Oom.FM.Forward.constImp (Oom.Miss false q1416) _ q1419
                             have q1421 := Oom.fuse_cancel _ _ _ _ _ _ q1264 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1422 := Oom.fuse_both _ _ _ _ _ _ q1421 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q1423 := Oom.fuse_pos _ _ _ _ _ _ q1422 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1272 q1242
                             have q1424 := Oom.FM.Forward.constImp (Oom.Miss false q1416) _ q1423
                             have q1425 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q35 (Oom.dot (Int.negSucc 0) q36 q56)))) (Oom.Miss false q689) (Oom.Miss false q57) _
                               (@Oom.Laws.L_mulRow_lo _ q2 _ (@Eq.refl ℕ (2 * c.k * q2))) q1415 q1420 q1424
                             have q1426 := Oom.fuse_cancel _ _ _ _ _ _ q784 q35 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1427 := Oom.fuse_both _ _ _ _ _ _ q1426 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1428 := Oom.fuse_pos _ _ _ _ _ _ q1427 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1425)
                             have q1429 := Oom.fuse_left _ _ _ _ _ _ q796 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1430 := Oom.fuse_cancel _ _ _ _ _ _ q1429 (Oom.L q4) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1431 := Oom.fuse_both _ _ _ _ _ _ q1430 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q1432 := Oom.fuse_neg _ _ _ _ _ _ q1431 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1428
                             have q1433 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1388 q1432)
                             have q1434 := Oom.fuse_cancel _ _ _ _ _ _ q784 (Oom.L q4) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1435 := Oom.fuse_both _ _ _ _ _ _ q1434 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1436 := Oom.fuse_pos _ _ _ _ _ _ q1435 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1433
                             have q1437 := Oom.fuse_left _ _ _ _ _ _ q796 (Oom.L q4) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1438 := Oom.fuse_cancel _ _ _ _ _ _ q1437 q19 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1439 := Oom.fuse_both _ _ _ _ _ _ q1438 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q1440 := Oom.fuse_neg _ _ _ _ _ _ q1439 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1436
                             have q1441 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1385 q1440)
                             have q1442 := Oom.fuse_cancel _ _ _ _ _ _ q784 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1443 := Oom.fuse_both _ _ _ _ _ _ q1442 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1444 := Oom.fuse_pos _ _ _ _ _ _ q1443 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1441
                             have q1445 := Oom.fuse_left _ _ _ _ _ _ q796 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1446 := Oom.fuse_cancel _ _ _ _ _ _ q1445 q21 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1447 := Oom.fuse_both _ _ _ _ _ _ q1446 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q1448 := Oom.fuse_neg _ _ _ _ _ _ q1447 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1444
                             have q1449 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1382 q1448)
                             have q1450 := Oom.fuse_pos _ _ _ _ _ _ q786 rfl rfl rfl true _ Oom.miss_zero q1449
                             have q1451 := Oom.fuse_left _ _ _ _ _ _ q796 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1452 := Oom.fuse_cancel _ _ _ _ _ _ q1451 q788 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1453 := Oom.fuse_both _ _ _ _ _ _ q1452 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q1454 := Oom.fuse_neg _ _ _ _ _ _ q1453 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q1450
                             have q1458 := fun (q1300 : Nat.lt (Fintype.card (Fin q4)) q3) => have q1378 := (fun (q1376 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q788 (Oom.dot (Int.negSucc 0) q21 Oom.dotZ)))) =>
                               And.left (Oom.Laws.L_ltRow _ _ q1300) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q21 q788 _ _ rfl) q1376) :); have q1455 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1378 q1454) :);
                               have q1456 := (Oom.fuse_pos _ _ _ _ _ _ q1293 rfl rfl rfl false _ Oom.miss_zero q1455 :);
                               (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q788 (Oom.dot (Int.ofNat 1) q801 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q3 _ (@Oom.eq_le q3 _
                                  (@Oom.fcard _ _))) q1375 q1456 :)
                             exact Nat.le_antisymm (Nat.le_of_not_gt q1299) (Nat.le_of_not_gt q1458)))

abbrev Tick := Fin c.T
abbrev Input := c.Setting × c.Socket

def fastPublic := c.T ^ ⌜100000⌝
def fastExp := c.E * c.s ^ ⌜300⌝
def fastCost := c.fastExp / c.H

@[ext] structure FastInst (b : ℕ) where
  exponent : Signed c.fastExp
  code : Fin c.H → Bits b
  read : Fin c.H → Fin (c.T / c.H) → c.Tick

section
variable (b : ℕ)
instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.FastInst.bus : Bus (FastInst c b) := Bus.equiv
  (Equiv.mk (fun p : FastInst c b => (p.exponent, (p.code, p.read))) (fun t : Signed c.fastExp × (Fin c.H → Bits b) × (Fin c.H → Fin (c.T / c.H) → c.Tick) => (⟨t.1, t.2.1, t.2.2⟩ : FastInst c b)) (fun _ => rfl) (fun _ => rfl))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.FastInst.bus_width :
    width (FastInst c b) = width (Signed c.fastExp × (Fin c.H → Bits b) × (Fin c.H → Fin (c.T / c.H) → c.Tick)) := rfl

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.FastInst.bus_mk :
    Gates (fun t : Signed c.fastExp × (Fin c.H → Bits b) × (Fin c.H → Fin (c.T / c.H) → c.Tick) => (⟨t.1, t.2.1, t.2.2⟩ : FastInst c b)) 0 := Cost.own (Signed c.fastExp × (Fin c.H → Bits b) × (Fin c.H → Fin (c.T / c.H) → c.Tick))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.FastInst.bus_proj_exponent :
    Gates (fun p : FastInst c b => p.exponent) 0 :=
  let h : Cost (.own (FastInst c b)) (fun p : FastInst c b => (p.exponent, (p.code, p.read))) 0 := Cost.own (FastInst c b)
  (Cost.fst h)

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.FastInst.bus_proj_code :
    Gates (fun p : FastInst c b => p.code) 0 :=
  let h : Cost (.own (FastInst c b)) (fun p : FastInst c b => (p.exponent, (p.code, p.read))) 0 := Cost.own (FastInst c b)
  (Cost.fst (Cost.snd h))

lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.FastInst.bus_proj_read :
    Gates (fun p : FastInst c b => p.read) 0 :=
  let h : Cost (.own (FastInst c b)) (fun p : FastInst c b => (p.exponent, (p.code, p.read))) 0 := Cost.own (FastInst c b)
  (Cost.snd (Cost.snd h))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.FastInst.bus_pin : Finite (Pin (FastInst c b)) :=
  inferInstanceAs (Finite (Pin (Signed c.fastExp × (Fin c.H → Bits b) × (Fin c.H → Fin (c.T / c.H) → c.Tick))))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.FastInst.bus_finite : Finite (FastInst c b) := Bus.finite (FastInst c b)

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Scale.FastInst.bus_ready : Ready (FastInst c b) :=
  Ready.equiv
    (Equiv.mk (fun p : FastInst c b => (p.exponent, (p.code, p.read))) (fun t : Signed c.fastExp × (Fin c.H → Bits b) × (Fin c.H → Fin (c.T / c.H) → c.Tick) => (⟨t.1, t.2.1, t.2.2⟩ : FastInst c b)) (fun _ => rfl) (fun _ => rfl))
instance : Fintype (c.FastInst b) := .ofFinite _
end

/-- A low-cost representation of a function of worker settings and socket bits,
with no Tag calls.

Small public controller given `a` bits. The controller can reject (zero contribution);
otherwise it gives an exponent and, per lane, a short code and a list of ticks.
Each lane does a checks-and-guesses computation using that code and those ticks'
settings and socket bits. Multiply results over lanes and weight by a power of two.
Sum over all controller bit strings. See `Fast.eval`. -/
structure Fast where
  a : ℕ
  b : ℕ
  a_le : a ≤ c.fastPublic
  b_le : b ≤ c.fastPublic
  inst : Bits a → Option (c.FastInst b)
  gates : Gates inst c.fastPublic
  localSum : Bits b × (Fin (c.T / c.H) → c.Input) → ℚ
  cheap : Checks localSum c.fastCost c.fastCost


variable {c : Scale}

def Fast.eval (f : c.Fast) (x : c.Tick → c.Input) : ℚ :=
  ∑ u, (f.inst u).elim 0 (fun p =>
    2 ^ p.exponent.val * ∏ i, f.localSum (p.code i, x ∘ p.read i))

end Scale
end OAI.NumberTheory.HeckeWeil.Flats
