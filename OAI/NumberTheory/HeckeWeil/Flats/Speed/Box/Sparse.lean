-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Post

/-!
# Posting sparse chunks

Transport many chunks per slot along a permutation of slots,
with calls bounded in terms of active chunks. Compact at the sending end.
Use one letter to certify the receivers' knowledge of packed addresses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

namespace Mail

def active {k : ℕ} (m w : ℕ) (j : Fin k) := w * j.val < m

lemma pop_active (k m w : ℕ) :
    w * pop (active (k := k) m w) ≤ m + w := by
  rcases w.eq_zero_or_pos with rfl | wp
  · simp
  have f (j : Fin k) (h : active m w j) : j.val < m / w + 1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le wp).mpr (by rw [mul_comm]; exact h.le))
  have le : pop (active (k := k) m w) ≤ m / w + 1 := by
    nth_rw 1 [← Nat.card_fin (m / w + 1)]
    refine Nat.card_le_card_of_injective (fun j => ⟨_, f j.val j.property⟩) ?_
    exact fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val (m / w + 1)) e))
  apply (Nat.mul_le_mul_left w le).trans
  rw [mul_add, mul_one]
  gcongr
  exact Nat.mul_div_le ..

variable {c : Scale} (f : Focus c)

def linear : Address f ≃ Fin (Nat.card (Address f)) :=
  finProdFinEquiv.trans (finCongr (by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := count c
                                       let q3 := Nat.card (Fin q2 × Fin f.b)
                                       let q4 := q2 * f.b
                                       let q6 := Oom.L q4
                                       let q7 := Oom.L f.b
                                       let q8 := Oom.L q2
                                       let q10 := Oom.dot (Int.negSucc 0) q6 Oom.dotZ
                                       have q12 := fun (q5 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.ofNat 1) q8 Oom.dotZ))))) (q9 : Oom.Miss false (Oom.dot
                                         (Int.negSucc 0) Oom.dotU q10)) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q4)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q6 _ _ _ (@Oom.Order.step _ _ q8 q7 _ _ rfl) rfl) q5) q9
                                       have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                       let q14 := Oom.V c.R0
                                       have q15 := Oom.fuse_right _ _ _ _ _ _ q13 q14 (Int.ofNat 20000) (Int.negSucc 19999) rfl
                                       have q16 := Oom.fuse_left _ _ _ _ _ _ q15 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                       let q17 := Oom.V (2 ^ f.bits)
                                       have q18 := Oom.fuse_right _ _ _ _ _ _ q16 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have q19 := Oom.fuse_left _ _ _ _ _ _ q18 q7 (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have q22 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                       have q23 := Oom.fuse_left _ _ _ _ _ _ q22 q14 (Int.negSucc 19999) (Int.negSucc 19999) rfl
                                       have q24 := Oom.fuse_left _ _ _ _ _ _ q23 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have q28 := Oom.eq_le q2 _ (@Eq.refl ℕ (c.r0 ^ shield 20000 :))
                                       have q29 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 20000 :)) _ (shield_eq 20000) (@Eq.refl Bool true)
                                       have q30 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20000)
                                       have q31 := Oom.fuse_right _ _ _ _ _ _ q30 q14 (Int.ofNat 20000) (Int.negSucc 0) rfl
                                       let q32 := Oom.L c.r0
                                       have q33 := Oom.fuse_left _ _ _ _ _ _ q31 q32 (Int.ofNat 20000) (Int.ofNat 1) rfl
                                       let q34 := Oom.L (c.r0 ^ shield 20000)
                                       have q35 := Oom.fuse_cancel _ _ _ _ _ _ q33 q34 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have q37 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
                                       have q38 := Oom.fuse_right _ _ _ _ _ _ q13 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                                       let q39 := Oom.L (2 ^ c.R0)
                                       have q40 := Oom.fuse_left _ _ _ _ _ _ q38 q39 (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q43 := Oom.fuse_cancel _ _ _ _ _ _ q22 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q44 := Oom.fuse_cancel _ _ _ _ _ _ q43 q39 (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have q46 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R0 :))
                                       have q47 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q39 (Oom.dot (Int.ofNat 1) q14 Oom.dotZ))) q46
                                       have q48 := Oom.fuse_pos _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q47
                                       have q49 := Oom.fuse_neg _ _ _ _ _ _ q42 rfl rfl rfl false false q48
                                       have q50 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 (Oom.dot (Int.ofNat 1) q39 Oom.dotZ)))) _ q37 q49
                                       have q51 := Oom.fuse_cancel _ _ _ _ _ _ q43 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have q53 := Oom.fuse_pos _ _ _ _ _ _ q52 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q50)
                                       have q54 := Oom.fuse_neg _ _ _ _ _ _ q36 rfl rfl rfl false false q53
                                       have q55 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000) (Int.ofNat 20000000000000000000000000000000000000001)
                                       have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 q14 (Int.negSucc 19999) (Int.ofNat 1) rfl
                                       have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                       let q59 := Oom.V (shield 1000000000000000000 * c.M)
                                       have q61 := fun (q58 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q14 (Oom.dot (Int.negSucc 0) q59 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q59 q14 _ _ rfl) q58)
                                       have q62 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                       have q63 := Oom.fuse_left _ _ _ _ _ _ q62 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                       have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 q59 (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have q65 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                       have q66 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q65
                                       have q67 := Oom.fuse_cancel _ _ _ _ _ _ q22 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                       have q71 := fun (q69 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                         (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q69)
                                       have q72 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                       have q73 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q72)
                                       have q74 := Oom.fuse_cancel _ _ _ _ _ _ q22 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                       have q76 := Oom.fuse_pos _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q73
                                       have q77 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                       have q80 := Oom.fuse_neg _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q76
                                       have q81 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q71 q80)
                                       have q82 := Oom.fuse_pos _ _ _ _ _ _ q68 rfl rfl rfl true _ Oom.miss_zero q81
                                       have q83 := Oom.fuse_neg _ _ _ _ _ _ q66 rfl rfl rfl false false q82
                                       have q84 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q59 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                         (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q83
                                       have q85 := Oom.fuse_cancel _ _ _ _ _ _ q22 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                       have q87 := Oom.fuse_pos _ _ _ _ _ _ q86 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q84)
                                       have q88 := Oom.fuse_left _ _ _ _ _ _ q13 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 q14 (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q65
                                       have q91 := Oom.fuse_neg _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q87
                                       have q92 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q61 q91)
                                       have q93 := Oom.fuse_pos _ _ _ _ _ _ q57 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q92
                                       have q94 := Oom.fuse_cancel _ _ _ _ _ _ q15 q34 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                       have q96 := Oom.fuse_neg _ _ _ _ _ _ q95 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q93
                                       let q97 := Oom.dot (Int.negSucc 0) q34 Oom.dotZ
                                       have q98 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q34 (Oom.dot (Int.ofNat 20000) q32 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                         (Int.negSucc 0) Oom.dotU q97)) _ q29 q54 q96
                                       have q99 := Oom.fuse_cancel _ _ _ _ _ _ q22 q14 (Int.negSucc 19999) (Int.ofNat 20000) rfl
                                       have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 q34 (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have q102 := Oom.fuse_pos _ _ _ _ _ _ q101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q98)
                                       have q103 := Oom.fuse_left _ _ _ _ _ _ q15 q34 (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q106 := Oom.fuse_neg _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q102
                                       have q107 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.ofNat 1) q34 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q28) q106
                                       have q108 := Oom.fuse_cancel _ _ _ _ _ _ q99 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have q110 := Oom.fuse_pos _ _ _ _ _ _ q109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q107)
                                       have q111 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.b_eq c f))
                                       have q112 := Oom.fuse_right _ _ _ _ _ _ q13 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
                                       let q113 := Oom.L (2 ^ f.d)
                                       have q114 := Oom.fuse_left _ _ _ _ _ _ q112 q113 (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 q7 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q117 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ f.d :))
                                       have q118 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (@Focus.binary c f))
                                       let q119 := Oom.V f.d
                                       have q120 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q119 (Oom.dot (Int.ofNat 1) q17 Oom.dotZ))) q118
                                       have q121 := Oom.fuse_cancel _ _ _ _ _ _ q22 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q122 := Oom.fuse_cancel _ _ _ _ _ _ q121 q119 (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q124 := Oom.fuse_pos _ _ _ _ _ _ q123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q120
                                       have q125 := Oom.fuse_left _ _ _ _ _ _ q112 q119 (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have q126 := Oom.fuse_cancel _ _ _ _ _ _ q125 q113 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q128 := Oom.fuse_neg _ _ _ _ _ _ q127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q124
                                       have q129 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q113 (Oom.dot (Int.ofNat 1) q119 Oom.dotZ)))) _ q117 q128
                                       have q130 := Oom.fuse_cancel _ _ _ _ _ _ q121 q113 (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q132 := Oom.fuse_pos _ _ _ _ _ _ q131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q129)
                                       have q133 := Oom.fuse_neg _ _ _ _ _ _ q116 rfl rfl rfl false false q132
                                       have q134 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q7 (Oom.dot (Int.ofNat 1) q113 Oom.dotZ)))) _ q111 q133
                                       have q135 := Oom.fuse_pos _ _ _ _ _ _ q27 rfl rfl rfl true _ q110 (Oom.FM.Forward.toHolds _ _ q134)
                                       have q136 := Oom.fuse_neg _ _ _ _ _ _ q21 rfl rfl rfl false false q135
                                       have q137 := Oom.fuse_right _ _ _ _ _ _ q15 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                       have q140 := Oom.fuse_cancel _ _ _ _ _ _ q23 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                       have q142 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor (2 ^ f.bits :))
                                       have q143 := Oom.fuse_pos _ _ _ _ _ _ q141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q93 q142
                                       have q144 := Oom.fuse_neg _ _ _ _ _ _ q139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q143
                                       have q145 := Oom.fuse_cancel _ _ _ _ _ _ q22 q14 (Int.ofNat 20000) (Int.negSucc 19999) rfl
                                       have q146 := Oom.fuse_cancel _ _ _ _ _ _ q145 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have q147 := Oom.fuse_cancel _ _ _ _ _ _ q146 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       let q150 := Oom.L q3
                                       have q153 := Oom.fuse_right _ _ _ _ _ _ q13 q14 (Int.negSucc 19999) (Int.ofNat 20000) rfl
                                       have q154 := Oom.fuse_right _ _ _ _ _ _ q153 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q155 := Oom.fuse_left _ _ _ _ _ _ q154 q150 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q156 := Oom.fuse_cancel _ _ _ _ _ _ q155 q6 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       let q159 := Oom.L (Nat.card (Fin q2) * Nat.card (Fin f.b))
                                       let q160 := Oom.dot (Int.negSucc 0) q159 Oom.dotZ
                                       have q162 := fun (q158 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q150 q160))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ q3 (@Oom.eq_bwd _ q3 (@Nat.card_prod _ _)))
                                         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q159 q150 _ q160 rfl) q158)
                                       let q164 := Oom.L (Nat.card (Fin f.b))
                                       let q165 := Oom.L (Nat.card (Fin q2))
                                       have q169 := fun (q163 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q159 (Oom.dot (Int.negSucc 0) q164 (Oom.dot (Int.negSucc 0) q165 Oom.dotZ))))) (q166 : Oom.Miss false
                                         (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q165 Oom.dotZ))) (q167 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q164 Oom.dotZ))) =>
                                         Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q159 _ _ _ (@Oom.Order.step _ _ q165 q164 _ _ rfl) rfl) q163) q166 q167
                                       have q170 := Oom.fuse_left _ _ _ _ _ _ q154 q165 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q171 := Oom.fuse_left _ _ _ _ _ _ q170 q164 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                       have q172 := Oom.fuse_cancel _ _ _ _ _ _ q171 q159 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q174 := Oom.fuse_left _ _ _ _ _ _ q22 q14 (Int.ofNat 20000) (Int.ofNat 20000) rfl
                                       have q175 := Oom.fuse_cancel _ _ _ _ _ _ q174 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have q176 := Oom.fuse_left _ _ _ _ _ _ q175 q165 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q177 := Oom.fuse_cancel _ _ _ _ _ _ q176 q164 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       let q180 := Oom.dot (Int.negSucc 0) q8 Oom.dotZ
                                       have q182 := fun (q179 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q165 q180))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Nat.card_fin q2)))
                                         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q8 q165 _ q180 rfl) q179)
                                       have q184 := Oom.eq_le _ q2 (@Eq.refl ℕ (c.r0 ^ shield 20000 :))
                                       have q186 := fun (q183 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 q97))) => Oom.Laws.L_leRow _ _ q184 (@Oom.Order.restore _ _ _ _
                                         (@Oom.Order.step _ _ q34 q8 _ q97 rfl) q183)
                                       have q187 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 20000 :)) _ (shield_eq 20000) (@Eq.refl Bool true)
                                       have q188 := Oom.fuse_right _ _ _ _ _ _ q30 q14 (Int.negSucc 19999) (Int.ofNat 1) rfl
                                       have q189 := Oom.fuse_left _ _ _ _ _ _ q188 q32 (Int.negSucc 19999) (Int.negSucc 0) rfl
                                       have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 q34 (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q194 := fun (q192 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q32 (Oom.dot (Int.negSucc 0) q39 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                         (Scale.r0_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q39 q32 _ _ rfl) q192)
                                       have q195 := Oom.fuse_right _ _ _ _ _ _ q13 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q196 := Oom.fuse_left _ _ _ _ _ _ q195 q39 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q199 := Oom.fuse_cancel _ _ _ _ _ _ q22 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have q200 := Oom.fuse_cancel _ _ _ _ _ _ q199 q39 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q201 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have q202 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R0 :))
                                       have q203 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q39 (Oom.dot (Int.negSucc 0) q14 Oom.dotZ))) q202
                                       have q204 := Oom.fuse_pos _ _ _ _ _ _ q201 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q203
                                       have q205 := Oom.fuse_neg _ _ _ _ _ _ q198 rfl rfl rfl false false q204
                                       have q206 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q194 q205)
                                       have q207 := Oom.fuse_cancel _ _ _ _ _ _ q199 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have q209 := Oom.fuse_pos _ _ _ _ _ _ q208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q206
                                       have q210 := Oom.fuse_neg _ _ _ _ _ _ q191 rfl rfl rfl false false q209
                                       have q211 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q34 (Oom.dot (Int.negSucc 19999) q32 Oom.dotZ)))) _ q187 q210
                                       have q212 := Oom.fuse_cancel _ _ _ _ _ _ q145 q34 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q213 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have q214 := Oom.fuse_pos _ _ _ _ _ _ q213 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q211)
                                       have q215 := Oom.fuse_left _ _ _ _ _ _ q153 q34 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q216 := Oom.fuse_cancel _ _ _ _ _ _ q215 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q218 := Oom.fuse_neg _ _ _ _ _ _ q217 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q214
                                       have q219 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q186 q218)
                                       have q220 := Oom.fuse_cancel _ _ _ _ _ _ q145 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have q222 := Oom.fuse_pos _ _ _ _ _ _ q221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q219
                                       have q223 := Oom.fuse_left _ _ _ _ _ _ q153 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q224 := Oom.fuse_cancel _ _ _ _ _ _ q223 q165 (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q226 := Oom.fuse_neg _ _ _ _ _ _ q225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q222
                                       have q227 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q182 q226)
                                       have q228 := Oom.fuse_cancel _ _ _ _ _ _ q145 q165 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have q230 := Oom.fuse_pos _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q227
                                       have q232 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (Nat.card_fin f.b))
                                       have q234 := fun (q231 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q164 (Oom.dot (Int.negSucc 0) q7 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q232 (@Oom.Order.restore _ _ _ _
                                         (@Oom.Order.step _ _ q7 q164 _ _ rfl) q231)
                                       have q235 := Oom.fuse_right _ _ _ _ _ _ q13 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q236 := Oom.fuse_left _ _ _ _ _ _ q235 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q237 := Oom.fuse_cancel _ _ _ _ _ _ q236 q164 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q241 := fun (q239 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) q113 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                         (@Focus.b_eq c f))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q113 q7 _ _ rfl) q239)
                                       have q242 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ f.d :))
                                       have q244 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.binary c f))
                                       have q246 := fun (q243 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q119 (Oom.dot (Int.negSucc 0) q17 Oom.dotZ)))) => Oom.Laws.V_le _ _ q244 (@Oom.Order.restore _ _ _ _
                                         (@Oom.Order.step _ _ q17 q119 _ _ rfl) q243)
                                       have q247 := Oom.fuse_cancel _ _ _ _ _ _ q22 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have q248 := Oom.fuse_cancel _ _ _ _ _ _ q247 q119 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q249 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q250 := Oom.fuse_pos _ _ _ _ _ _ q249 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q246)
                                       have q251 := Oom.fuse_left _ _ _ _ _ _ q235 q119 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q252 := Oom.fuse_cancel _ _ _ _ _ _ q251 q113 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q253 := Oom.fuse_both _ _ _ _ _ _ q252 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q254 := Oom.fuse_neg _ _ _ _ _ _ q253 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q250
                                       have q255 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q113 (Oom.dot (Int.negSucc 0) q119 Oom.dotZ)))) _ q242 q254
                                       have q256 := Oom.fuse_cancel _ _ _ _ _ _ q247 q113 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q258 := Oom.fuse_pos _ _ _ _ _ _ q257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q255)
                                       have q259 := Oom.fuse_left _ _ _ _ _ _ q235 q113 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q260 := Oom.fuse_cancel _ _ _ _ _ _ q259 q7 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q261 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q262 := Oom.fuse_neg _ _ _ _ _ _ q261 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q258
                                       have q263 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q241 q262)
                                       have q264 := Oom.fuse_cancel _ _ _ _ _ _ q247 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q266 := Oom.fuse_pos _ _ _ _ _ _ q265 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q263
                                       have q267 := Oom.fuse_neg _ _ _ _ _ _ q238 rfl rfl rfl false false q266
                                       have q268 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q234 q267)
                                       have q269 := Oom.fuse_pos _ _ _ _ _ _ q178 rfl rfl rfl true _ q230 q268
                                       have q270 := Oom.fuse_neg _ _ _ _ _ _ q173 rfl rfl rfl false false q269
                                       have q271 := Oom.fuse_right _ _ _ _ _ _ q22 q14 (Int.negSucc 19999) (Int.negSucc 19999) rfl
                                       have q272 := Oom.fuse_cancel _ _ _ _ _ _ q271 q165 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q273 := Oom.fuse_both _ _ _ _ _ _ q272 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                       have q274 := Oom.fuse_pos _ _ _ _ _ _ q57 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q92
                                       have q275 := Oom.fuse_pos _ _ _ _ _ _ q273 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q274 q227
                                       let q276 := Oom.dot (Int.negSucc 0) q17 (Oom.dot (Int.negSucc 19999) q14 Oom.dotZ)
                                       let q277 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q159 q276)
                                       have q278 := Oom.FM.Forward.constImp (Oom.Miss false q277) _ q275
                                       have q279 := Oom.fuse_right _ _ _ _ _ _ q22 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q280 := Oom.fuse_cancel _ _ _ _ _ _ q279 q164 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q281 := Oom.fuse_both _ _ _ _ _ _ q280 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                       have q282 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                       have q283 := Oom.fuse_pos _ _ _ _ _ _ q282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q142
                                       have q284 := Oom.fuse_pos _ _ _ _ _ _ q281 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q283 q268
                                       have q285 := Oom.FM.Forward.constImp (Oom.Miss false q277) _ q284
                                       have q286 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q169 q270 q278 q285)
                                       have q287 := Oom.fuse_cancel _ _ _ _ _ _ q146 q159 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q289 := Oom.fuse_pos _ _ _ _ _ _ q288 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q286
                                       have q290 := Oom.fuse_left _ _ _ _ _ _ q154 q159 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q291 := Oom.fuse_cancel _ _ _ _ _ _ q290 q150 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q293 := Oom.fuse_neg _ _ _ _ _ _ q292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q289
                                       have q294 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q162 q293)
                                       have q295 := Oom.fuse_cancel _ _ _ _ _ _ q146 q150 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q297 := Oom.fuse_pos _ _ _ _ _ _ q296 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q294
                                       have q298 := Oom.fuse_neg _ _ _ _ _ _ q157 rfl rfl rfl true true q297
                                       have q301 := fun (q1 : Nat.lt q3 q4) => have q152 := (fun (q149 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q150 Oom.dotZ)))) => And.left
                                         (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q150 q6 _ _ rfl) q149) :); have q299 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q152 q298) :);
                                         have q300 := (Oom.fuse_pos _ _ _ _ _ _ q148 rfl rfl rfl false _ Oom.miss_zero q299 :); (Oom.FM.Forward.lift2 _ _ _ q12 q136 q144 q300 :)
                                       have q306 := fun (q303 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q159 (Oom.dot (Int.ofNat 1) q164 (Oom.dot (Int.ofNat 1) q165 Oom.dotZ))))) (q304 : Oom.Miss false
                                         (Oom.dot (Int.negSucc 0) Oom.dotU q160)) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q159 _ _ _ (@Oom.Order.step _ _ q165 q164 _ _ rfl) rfl) q303) q304
                                       have q307 := Oom.fuse_left _ _ _ _ _ _ q137 q165 (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have q308 := Oom.fuse_left _ _ _ _ _ _ q307 q164 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                       have q309 := Oom.fuse_cancel _ _ _ _ _ _ q308 q159 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q310 := Oom.fuse_both _ _ _ _ _ _ q309 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q311 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q2))
                                       have q312 := Oom.fuse_cancel _ _ _ _ _ _ q16 q165 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q314 := Oom.fuse_neg _ _ _ _ _ _ q313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q110
                                       have q315 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q165 (Oom.dot (Int.ofNat 1) q8 Oom.dotZ)))) _ q311 q314
                                       have q316 := Oom.fuse_cancel _ _ _ _ _ _ q99 q165 (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have q317 := Oom.fuse_both _ _ _ _ _ _ q316 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                       have q318 := Oom.fuse_pos _ _ _ _ _ _ q317 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q315)
                                       have q319 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin f.b))
                                       have q320 := Oom.fuse_left _ _ _ _ _ _ q112 q7 (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have q321 := Oom.fuse_cancel _ _ _ _ _ _ q320 q164 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q322 := Oom.fuse_both _ _ _ _ _ _ q321 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q323 := Oom.fuse_cancel _ _ _ _ _ _ q121 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q325 := Oom.fuse_pos _ _ _ _ _ _ q324 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q134)
                                       have q326 := Oom.fuse_neg _ _ _ _ _ _ q322 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q325
                                       have q327 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q164 (Oom.dot (Int.ofNat 1) q7 Oom.dotZ)))) _ q319 q326
                                       have q328 := Oom.fuse_left _ _ _ _ _ _ q140 q165 (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have q329 := Oom.fuse_cancel _ _ _ _ _ _ q328 q164 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q330 := Oom.fuse_both _ _ _ _ _ _ q329 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q331 := Oom.fuse_pos _ _ _ _ _ _ q330 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q318 (Oom.FM.Forward.toHolds _ _ q327)
                                       have q332 := Oom.fuse_neg _ _ _ _ _ _ q310 rfl rfl rfl false false q331
                                       have q333 := Oom.FM.Forward.lift2 _ _ _ q306 q332 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q160 _ q276 (@Oom.fuse_cancel _ _ _ _ _ q276 q137 q159 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                                         (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q143)
                                       have q334 := Oom.fuse_cancel _ _ _ _ _ _ q99 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q335 := Oom.fuse_cancel _ _ _ _ _ _ q334 q159 (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q337 := Oom.fuse_pos _ _ _ _ _ _ q336 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q333)
                                       have q338 := Oom.fuse_left _ _ _ _ _ _ q137 q159 (Int.ofNat 1) (Int.ofNat 1) rfl
                                       have q339 := Oom.fuse_cancel _ _ _ _ _ _ q338 q150 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q340 := Oom.fuse_both _ _ _ _ _ _ q339 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q341 := Oom.fuse_neg _ _ _ _ _ _ q340 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q337
                                       have q349 := fun (q345 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q7 q180)))) (q346 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q180))
                                         (q347 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q7 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q6 _ _ _
                                         (@Oom.Order.step _ _ q8 q7 _ q180 rfl) rfl) q345) q346 q347
                                       have q350 := Oom.fuse_right _ _ _ _ _ _ q223 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q351 := Oom.fuse_left _ _ _ _ _ _ q350 q7 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                       have q352 := Oom.fuse_cancel _ _ _ _ _ _ q351 q6 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q353 := Oom.fuse_both _ _ _ _ _ _ q352 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q354 := Oom.fuse_left _ _ _ _ _ _ q174 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q355 := Oom.fuse_cancel _ _ _ _ _ _ q354 q17 (Int.ofNat 1) (Int.negSucc 0) rfl
                                       have q356 := Oom.fuse_cancel _ _ _ _ _ _ q355 q7 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q357 := Oom.fuse_both _ _ _ _ _ _ q356 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q358 := Oom.fuse_pos _ _ _ _ _ _ q357 rfl rfl rfl true _ q222 q263
                                       have q359 := Oom.fuse_neg _ _ _ _ _ _ q353 rfl rfl rfl false false q358
                                       have q360 := Oom.fuse_cancel _ _ _ _ _ _ q271 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q361 := Oom.fuse_both _ _ _ _ _ _ q360 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                       have q362 := Oom.fuse_pos _ _ _ _ _ _ q361 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q274 q219
                                       let q363 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 q276)
                                       have q364 := Oom.FM.Forward.constImp (Oom.Miss false q363) _ q362
                                       have q365 := Oom.fuse_cancel _ _ _ _ _ _ q279 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                       have q366 := Oom.fuse_both _ _ _ _ _ _ q365 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                       have q367 := Oom.fuse_pos _ _ _ _ _ _ q366 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q283 q263
                                       have q368 := Oom.FM.Forward.constImp (Oom.Miss false q363) _ q367
                                       have q369 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q349 q359 q364 q368)
                                       have q370 := Oom.fuse_pos _ _ _ _ _ _ q148 rfl rfl rfl true _ Oom.miss_zero q369
                                       have q371 := Oom.fuse_left _ _ _ _ _ _ q154 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                       have q372 := Oom.fuse_cancel _ _ _ _ _ _ q371 q150 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q373 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                       have q374 := Oom.fuse_neg _ _ _ _ _ _ q373 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q370
                                       have q378 := fun (q302 : Nat.lt q4 q3) => have q344 := (fun (q342 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q150 q10))) => And.left (Oom.Laws.L_ltRow _ _ q302)
                                         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q6 q150 _ q10 rfl) q342) :); have q375 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q344 q374) :);
                                         have q376 := (Oom.fuse_pos _ _ _ _ _ _ q296 rfl rfl rfl false _ Oom.miss_zero q375 :);
                                         (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q150 (Oom.dot (Int.ofNat 1) q159 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q3 _ (@Oom.eq_le q3 _
                                            (@Nat.card_prod _ _))) q341 q376 :)
                                       exact Nat.le_antisymm (Nat.le_of_not_gt q301) (Nat.le_of_not_gt q378))))

set_option maxHeartbeats 4000000 in
lemma letter_width : width (Batch c → Address f) ≤ f.w := by (set_option backward.isDefEq.respectTransparency false in
                                                              let q2 := count c
                                                              let q3 := width (Fin q2 → Fin q2 × Fin f.b)
                                                              let q5 := Oom.V f.bits
                                                              let q6 := Oom.dot (Int.ofNat 1) q5 Oom.dotZ
                                                              let q7 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU q6
                                                              let q9 := Oom.dot (Int.negSucc 0) q5 Oom.dotZ
                                                              have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104999999999999999999999999999999999999999999999999979998999999999999999999999999999999999984)
                                                              have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q5 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q14 := @Eq.refl ℤ (Int.negSucc 104999999999999999999999999999999999999999999999999979998999999999999999999999999999999999983)
                                                              have q15 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.negSucc 103999999999999999999999999999999999999999999999999979998999999999999999999999999999999999983)
                                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q14
                                                              have q19 := fun (q4 : Oom.Miss false q7 → False) (q8 : Oom.Miss true (Oom.dot
                                                                (Int.negSucc 103999999999999999999999999999999999999999999999999979998999999999999999999999999999999999983) Oom.dotU q9) → False) => have q17 := (fun
                                                                (q11 : Oom.Holds false q7) => have q16 := (Oom.fuse_pos _ _ _ _ _ _ q15 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
                                                                (Int.negSucc 0) rfl) q11 :); (q8 q16 :) :); (Oom.pivot _ _ (fun (q10 : Oom.Miss false q7) => q4 q10) q17 :)
                                                              let q21 := Oom.V c.R0
                                                              let q22 := Oom.dot (Int.negSucc 999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q21 Oom.dotZ)
                                                              have q27 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                              have q28 := Oom.fuse_left _ _ _ _ _ _ q27 q5 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q21 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q30 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                              have q31 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999)
                                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q30
                                                              have q35 := fun (q20 : Oom.Miss false q22 → False) (q23 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999) q21 q6)) → False) (q24 : Oom.Miss false q7) => have q33 := (fun (q26 : Oom.Holds false q22) =>
                                                                have q32 := (Oom.fuse_pos _ _ _ _ _ _ q31 rfl rfl rfl false _ q24 q26 :); (q23 q32 :) :); (Oom.pivot _ _ (fun (q25 : Oom.Miss false q22) => q20 q25) q33 :)
                                                              let q37 := Oom.V (shield 1000000000000000000 * c.M)
                                                              have q39 := fun (q36 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q21 (Oom.dot (Int.negSucc 0) q37 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q37 q21 _ _ rfl) q36)
                                                              have q40 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                              have q41 := Oom.fuse_left _ _ _ _ _ _ q40 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q43 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                              have q44 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q43
                                                              have q45 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                              have q46 := Oom.fuse_left _ _ _ _ _ _ q45 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                              have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q43
                                                              have q49 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                              have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                              have q54 := fun (q52 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q52)
                                                              have q55 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                              have q56 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q55)
                                                              have q57 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                              have q59 := Oom.fuse_pos _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q56
                                                              have q60 := Oom.fuse_left _ _ _ _ _ _ q40 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                              have q63 := Oom.fuse_neg _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q59
                                                              have q64 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q54 q63)
                                                              have q65 := Oom.fuse_pos _ _ _ _ _ _ q51 rfl rfl rfl true _ Oom.miss_zero q64
                                                              have q66 := Oom.fuse_neg _ _ _ _ _ _ q48 rfl rfl rfl false false q65
                                                              have q67 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q37 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q66
                                                              have q68 := Oom.fuse_cancel _ _ _ _ _ _ q49 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                              have q70 := Oom.fuse_pos _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q67)
                                                              have q71 := Oom.fuse_neg _ _ _ _ _ _ q44 rfl rfl rfl false false q70
                                                              let q73 := Oom.L c.s
                                                              let q74 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q73 (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) q21 Oom.dotZ))
                                                              have q79 := Oom.fuse_left _ _ _ _ _ _ q49 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q80 := Oom.fuse_right _ _ _ _ _ _ q79 q21 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                              have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 q73 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q86 := fun (q72 : Oom.Miss false q74 → False) (q75 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q73 q6)) → False) (q76 : Oom.Miss false (Oom.dot
                                                                (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) q21 q6))) => have q84 := (fun (q78 : Oom.Holds false q74) =>
                                                                have q83 := (Oom.fuse_pos _ _ _ _ _ _ q82 rfl rfl rfl false _ q76 q78 :); (q75 q83 :) :); (Oom.pivot _ _ (fun (q77 : Oom.Miss false q74) => q72 q77) q84 :)
                                                              let q88 := Oom.L (2 ^ c.S)
                                                              have q90 := fun (q87 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q73 (Oom.dot (Int.negSucc 0) q88 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                                (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q88 q73 _ _ rfl) q87)
                                                              have q91 := Oom.fuse_right _ _ _ _ _ _ q40 q21 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                                              have q92 := Oom.fuse_left _ _ _ _ _ _ q91 q88 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                              have q93 := Oom.fuse_cancel _ _ _ _ _ _ q92 q73 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q95 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
                                                              let q97 := Oom.V (shield 1000000000000000000 * c.dS)
                                                              have q99 := fun (q96 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q97 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q97 _ _ _ rfl) q96)
                                                              have q100 := Oom.fuse_right _ _ _ _ _ _ q45 q21 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                              have q101 := Oom.fuse_left _ _ _ _ _ _ q100 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                                              have q102 := Oom.fuse_cancel _ _ _ _ _ _ q101 q97 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              let q105 := Oom.V (shield 1000000000000000000 * c.R)
                                                              have q107 := fun (q104 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q105 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q105 _ _ _ rfl) q104)
                                                              have q108 := Oom.fuse_right _ _ _ _ _ _ q40 q21 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                              have q109 := Oom.fuse_left _ _ _ _ _ _ q108 q105 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q110 := Oom.fuse_cancel _ _ _ _ _ _ q109 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q112 := Oom.fuse_right _ _ _ _ _ _ q45 q21 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                              have q113 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                              have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q105 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              let q117 := Oom.V (shield 1000000000000000000 * c.R0)
                                                              have q119 := fun (q116 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q117 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q117 _ _ _ rfl) q116)
                                                              have q120 := Oom.fuse_right _ _ _ _ _ _ q40 q21 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                              have q121 := Oom.fuse_left _ _ _ _ _ _ q120 q117 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q122 := Oom.fuse_cancel _ _ _ _ _ _ q121 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q124 := Oom.fuse_cancel _ _ _ _ _ _ q49 q21 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                              have q125 := Oom.fuse_cancel _ _ _ _ _ _ q124 q117 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q126 := Oom.fuse_both _ _ _ _ _ _ q125 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q127 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q117 (Oom.dot (Int.negSucc 999999999999999999) q21 Oom.dotZ)))
                                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                              have q128 := Oom.fuse_pos _ _ _ _ _ _ q126 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q127
                                                              have q129 := Oom.fuse_neg _ _ _ _ _ _ q123 rfl rfl rfl false false q128
                                                              have q130 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q119 q129)
                                                              have q131 := Oom.fuse_cancel _ _ _ _ _ _ q124 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q133 := Oom.fuse_pos _ _ _ _ _ _ q132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q130
                                                              have q134 := Oom.fuse_neg _ _ _ _ _ _ q115 rfl rfl rfl false false q133
                                                              have q135 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q105 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q134
                                                              have q136 := Oom.fuse_cancel _ _ _ _ _ _ q49 q21 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                              have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 q105 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q139 := Oom.fuse_pos _ _ _ _ _ _ q138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q135)
                                                              have q140 := Oom.fuse_neg _ _ _ _ _ _ q111 rfl rfl rfl false false q139
                                                              have q141 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q107 q140)
                                                              have q142 := Oom.fuse_cancel _ _ _ _ _ _ q136 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q144 := Oom.fuse_pos _ _ _ _ _ _ q143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q141
                                                              have q145 := Oom.fuse_neg _ _ _ _ _ _ q103 rfl rfl rfl false false q144
                                                              have q146 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q97 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q145
                                                              have q147 := Oom.fuse_cancel _ _ _ _ _ _ q49 q21 (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                              have q148 := Oom.fuse_cancel _ _ _ _ _ _ q147 q97 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q149 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q150 := Oom.fuse_pos _ _ _ _ _ _ q149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q146)
                                                              have q151 := Oom.fuse_left _ _ _ _ _ _ q91 q97 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q152 := Oom.fuse_cancel _ _ _ _ _ _ q151 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q153 := Oom.fuse_both _ _ _ _ _ _ q152 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q154 := Oom.fuse_neg _ _ _ _ _ _ q153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q150
                                                              have q155 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q99 q154)
                                                              have q156 := Oom.fuse_cancel _ _ _ _ _ _ q147 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q158 := Oom.fuse_pos _ _ _ _ _ _ q157 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q155
                                                              have q159 := Oom.fuse_left _ _ _ _ _ _ q91 (Oom.V c.S) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q160 := Oom.fuse_cancel _ _ _ _ _ _ q159 q88 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q162 := Oom.fuse_neg _ _ _ _ _ _ q161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q158
                                                              have q163 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q88 (Oom.dot (Int.negSucc 0) (Oom.V c.S) Oom.dotZ)))) _ q95 q162
                                                              have q164 := Oom.fuse_cancel _ _ _ _ _ _ q147 q88 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q166 := Oom.fuse_pos _ _ _ _ _ _ q165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q163)
                                                              have q167 := Oom.fuse_neg _ _ _ _ _ _ q94 rfl rfl rfl false false q166
                                                              let q169 := Oom.L f.d
                                                              let q170 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q169 (Oom.dot (Int.negSucc 0) q73 Oom.dotZ))
                                                              have q175 := Oom.fuse_right _ _ _ _ _ _ q79 q73 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q176 := Oom.fuse_cancel _ _ _ _ _ _ q175 q169 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q181 := fun (q168 : Oom.Miss false q170 → False) (q171 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q169 q6)) → False) (q172 : Oom.Miss false
                                                                (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q73 q6))) => have q179 := (fun (q174 : Oom.Holds false q170) => have q178 := (Oom.fuse_pos _ _ _ _ _ _ q177
                                                                (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q172 q174 :); (q171 q178 :) :); (Oom.pivot _ _ (fun (q173 : Oom.Miss false q170) => q168 q173) q179 :)
                                                              have q184 := fun (q182 : Oom.Miss false q170) => Oom.Laws.L_leRow _ _ (@Focus.d_low c f) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q73 q169 _ _ rfl) q182)
                                                              have q185 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.binary c f))
                                                              have q186 := Oom.fuse_right _ _ _ _ _ _ q40 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              let q187 := Oom.L (2 ^ f.bits)
                                                              have q188 := Oom.fuse_left _ _ _ _ _ _ q186 q187 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q189 := Oom.fuse_cancel _ _ _ _ _ _ q188 q169 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q190 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q191 := Oom.fuse_cancel _ _ _ _ _ _ q49 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q192 := Oom.fuse_cancel _ _ _ _ _ _ q191 q187 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q194 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ f.bits :))
                                                              have q195 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q187 q6)) q194
                                                              have q196 := Oom.fuse_pos _ _ _ _ _ _ q193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q195
                                                              have q197 := Oom.fuse_neg _ _ _ _ _ _ q190 rfl rfl rfl false false q196
                                                              have q198 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q169 (Oom.dot (Int.ofNat 1) q187 Oom.dotZ)))) _ q185 q197
                                                              have q199 := Oom.combine _ _ _ q86 (Oom.FM.Forward.lift1 _ _ q90 q167) (Oom.combine _ _ _ q181 q184 q198)
                                                              have q200 := Oom.combine _ _ _ q35 (Oom.FM.Forward.lift1 _ _ q39 q71) q199
                                                              let q203 := Oom.dot (Int.negSucc 103999999999999999999999999999999999999999999999999999999) q21 q9
                                                              let q204 := Oom.dot (Int.negSucc 0) Oom.dotU q203
                                                              let q205 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 103999999999999999999999999999999999999999999999999979999) q21 Oom.dotZ)
                                                              have q209 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                              have q210 := Oom.fuse_left _ _ _ _ _ _ q209 q5 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                              have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 q21 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q212 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                              have q213 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999)
                                                                (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q212
                                                              have q216 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 103999999999999999999999999999999999999999999999999980000)
                                                                (Int.ofNat 103999999999999999999999999999999999999999999999999979999999999999999999999999999999999999999)
                                                              have q217 := Oom.fuse_cancel _ _ _ _ _ _ q216 q21 (Int.negSucc 103999999999999999999999999999999999999999999999999979999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q218 := @Eq.refl ℤ (Int.negSucc 103999999999999999999999999999999999999999999999999979999999999999999999999999999999999999998)
                                                              have q219 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q218
                                                              have q221 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 103999999999999999999999999999999999999999999999999979999) (Int.ofNat 1)
                                                              have q222 := Oom.fuse_left _ _ _ _ _ _ q221 q5 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                              have q223 := Oom.fuse_cancel _ _ _ _ _ _ q222 q21 (Int.negSucc 103999999999999999999999999999999999999999999999999979998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q224 := @Eq.refl ℤ (Int.negSucc 103999999999999999999999999999999999999999999999999979998999999999999999999999999999999999983)
                                                              have q225 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.ofNat 16) (Int.negSucc 999999999999999999999999999999999999)
                                                                (Int.negSucc 103999999999999999999999999999999999999999999999999979998999999999999999999999999999999999983) q224
                                                              have q229 := fun (q201 : Oom.Miss false q22 → False) (q202 : Oom.Miss true q204 → Oom.Miss true q205 → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot
                                                                (Int.negSucc 103999999999999999999999999999999999999999999999999979998) q21 q9)) → False) (q206 : Oom.Miss true (Oom.dot
                                                                (Int.negSucc 103999999999999999999999999999999999999999999999999979998999999999999999999999999999999999983) Oom.dotU q9)) => have q214 := (Oom.weaken true true
                                                                (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                (Int.negSucc 103999999999999999999999999999999999999999999999999979998999999999999999999999999999999999983) q9 rfl q206 :); have q227 := (fun (q208 : Oom.Holds false q22) =>
                                                                have q215 := (Oom.fuse_pos _ _ _ _ _ _ q213 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q214 q208 :); have q220 := (Oom.fuse_pos _ _ _ _ _ _ q219
                                                                (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q208 :);
                                                                have q226 := (Oom.fuse_pos _ _ _ _ _ _ q225 rfl rfl rfl true _ q206 q208 :); (q202 q215 q220 q226 :) :); (Oom.pivot _ _ (fun (q207 : Oom.Miss false q22) => q201 q207) q227 :)
                                                              let q231 := Oom.L c.R0
                                                              let q232 := Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.ofNat 1) q231 (Oom.dot (Int.negSucc 103999999999999999999999999999999999999999999999999979999) q21 q9))
                                                              have q240 := Oom.fuse_right _ _ _ _ _ _ q49 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q241 := Oom.fuse_both _ _ _ _ _ _ q240 q21 (Int.ofNat 1) (Int.negSucc 103999999999999999999999999999999999999999999999999979999)
                                                                (Int.negSucc 103999999999999999999999999999999999999999999999999979998) rfl
                                                              have q242 := Oom.fuse_cancel _ _ _ _ _ _ q241 q231 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q243 := Oom.fuse_both _ _ _ _ _ _ q242 Oom.dotU (Int.ofNat 0) (Int.ofNat 16) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
                                                              have q246 := fun (q230 : Oom.Miss true q204 → Oom.Miss true q232 → Oom.Miss true q205 → False) (q233 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                                (Int.negSucc 0) q231 (Oom.dot (Int.ofNat 1) q21 Oom.dotZ))) → False) (q234 : Oom.Miss true q204) (q235 : Oom.Miss true q205) (q236 : Oom.Miss true (Oom.dot
                                                                (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 103999999999999999999999999999999999999999999999999979998) q21 q9))) => have q238 := (fun (q237 : Oom.Miss true q232) =>
                                                                q230 q234 q237 q235 :); have q245 := (fun (q239 : Oom.Holds true q232) => have q244 := (Oom.fuse_pos _ _ _ _ _ _ q243 rfl rfl rfl false _ q236 q239 :); (q233 q244 :) :);
                                                                (Oom.pivot _ _ q238 q245 :)
                                                              let q248 := Oom.L (Nat.card (Fin q2))
                                                              let q249 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q248 (Oom.dot (Int.ofNat 20000) q21 Oom.dotZ))
                                                              let q251 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q248 (Oom.dot (Int.negSucc 103999999999999999999999999999999999999999999999999999999) q21 Oom.dotZ))
                                                              have q257 := Oom.fuse_left _ _ _ _ _ _ q49 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q258 := Oom.fuse_both _ _ _ _ _ _ q257 q21 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 20000)
                                                                (Int.negSucc 103999999999999999999999999999999999999999999999999979999) rfl
                                                              have q259 := Oom.fuse_left _ _ _ _ _ _ q258 q231 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q260 := Oom.fuse_cancel _ _ _ _ _ _ q259 q248 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q261 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
                                                              have q263 := Oom.fuse_both _ _ _ _ _ _ q49 q21 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 20000)
                                                                (Int.negSucc 103999999999999999999999999999999999999999999999999979999) rfl
                                                              have q264 := Oom.fuse_cancel _ _ _ _ _ _ q263 q248 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q269 := fun (q247 : Oom.Miss false q249 → False) (q250 : Oom.Miss true q204 → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.ofNat 1) q248 (Oom.dot
                                                                (Int.ofNat 1) q231 q203))) → Oom.Miss true q251 → False) (q252 : Oom.Miss true q204) (q253 : Oom.Miss true q232) (q254 : Oom.Miss true q205) => have q267 := (fun
                                                                (q256 : Oom.Holds false q249) => have q262 := (Oom.fuse_pos _ _ _ _ _ _ q261 rfl rfl rfl true _ q253 q256 :); have q266 := (Oom.fuse_pos _ _ _ _ _ _ q265 (@Eq.refl Bool true)
                                                                (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q254 q256 :); (q250 q252 q262 q266 :) :); (Oom.pivot _ _ (fun (q255 : Oom.Miss false q249) => q247 q255) q267 :)
                                                              have q270 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q2))
                                                              have q271 := Oom.fuse_right _ _ _ _ _ _ q40 q21 (Int.ofNat 20000) (Int.negSucc 19999) rfl
                                                              have q272 := Oom.fuse_left _ _ _ _ _ _ q271 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q273 := Oom.fuse_cancel _ _ _ _ _ _ q272 q248 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              let q275 := c.r0 ^ shield 20000
                                                              have q276 := Oom.Laws.L_leRow _ _ (Oom.eq_le q2 _ (@Eq.refl ℕ q275))
                                                              have q277 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q275) _ (shield_eq 20000) (@Eq.refl Bool true)
                                                              have q278 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20000)
                                                              have q279 := Oom.fuse_right _ _ _ _ _ _ q278 q21 (Int.ofNat 20000) (Int.negSucc 0) rfl
                                                              have q280 := Oom.fuse_left _ _ _ _ _ _ q279 (Oom.L c.r0) (Int.ofNat 20000) (Int.ofNat 1) rfl
                                                              let q281 := Oom.L q275
                                                              have q282 := Oom.fuse_cancel _ _ _ _ _ _ q280 q281 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q284 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
                                                              have q285 := Oom.fuse_right _ _ _ _ _ _ q40 q21 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              let q286 := Oom.L (2 ^ c.R0)
                                                              have q287 := Oom.fuse_left _ _ _ _ _ _ q285 q286 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q288 := Oom.fuse_cancel _ _ _ _ _ _ q287 (Oom.L c.r0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q290 := Oom.fuse_cancel _ _ _ _ _ _ q49 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q291 := Oom.fuse_cancel _ _ _ _ _ _ q290 q286 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q293 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R0 :))
                                                              have q294 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q286 (Oom.dot (Int.ofNat 1) q21 Oom.dotZ))) q293
                                                              have q295 := Oom.fuse_pos _ _ _ _ _ _ q292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q294
                                                              have q296 := Oom.fuse_neg _ _ _ _ _ _ q289 rfl rfl rfl false false q295
                                                              let q297 := Oom.dot (Int.ofNat 1) q286 Oom.dotZ
                                                              have q298 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.r0) q297))) _ q284 q296
                                                              have q299 := Oom.fuse_cancel _ _ _ _ _ _ q290 (Oom.L c.r0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q301 := Oom.fuse_pos _ _ _ _ _ _ q300 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q298)
                                                              have q302 := Oom.fuse_neg _ _ _ _ _ _ q283 rfl rfl rfl false false q301
                                                              have q303 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000) (Int.ofNat 20000000000000000000000000000000000000001)
                                                              have q304 := Oom.fuse_cancel _ _ _ _ _ _ q303 q21 (Int.negSucc 19999) (Int.ofNat 1) rfl
                                                              have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                                              have q306 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q39 q71)
                                                              have q307 := Oom.fuse_pos _ _ _ _ _ _ q305 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q306
                                                              have q308 := Oom.fuse_cancel _ _ _ _ _ _ q271 q281 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q309 := Oom.fuse_both _ _ _ _ _ _ q308 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                              have q310 := Oom.fuse_neg _ _ _ _ _ _ q309 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q307
                                                              have q311 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q281 (Oom.dot (Int.ofNat 20000) (Oom.L c.r0) Oom.dotZ))))
                                                                (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q281 Oom.dotZ))) _ q277 q302 q310
                                                              have q312 := Oom.fuse_cancel _ _ _ _ _ _ q49 q21 (Int.negSucc 19999) (Int.ofNat 20000) rfl
                                                              have q313 := Oom.fuse_cancel _ _ _ _ _ _ q312 q281 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q314 := Oom.fuse_both _ _ _ _ _ _ q313 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q315 := Oom.fuse_pos _ _ _ _ _ _ q314 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q311)
                                                              have q316 := Oom.fuse_left _ _ _ _ _ _ q271 q281 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q319 := Oom.fuse_neg _ _ _ _ _ _ q318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q315
                                                              have q320 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) (Oom.dot (Int.ofNat 1) q281 Oom.dotZ)))) _ q276 q319
                                                              have q321 := Oom.fuse_cancel _ _ _ _ _ _ q312 (Oom.L q2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q322 := Oom.fuse_both _ _ _ _ _ _ q321 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q323 := Oom.fuse_pos _ _ _ _ _ _ q322 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q320)
                                                              have q324 := Oom.fuse_neg _ _ _ _ _ _ q274 rfl rfl rfl false false q323
                                                              have q325 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q248 (Oom.dot (Int.ofNat 1) (Oom.L q2) Oom.dotZ)))) _ q270 q324
                                                              let q327 := Oom.L (width (Fin q2))
                                                              let q328 := Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q327 (Oom.dot (Int.ofNat 1) q231 Oom.dotZ))
                                                              let q330 := Oom.dot (Int.ofNat 1) q248 q203
                                                              let q331 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q327 q330)
                                                              have q337 := Oom.fuse_left _ _ _ _ _ _ q257 q21 (Int.negSucc 103999999999999999999999999999999999999999999999999999999)
                                                                (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
                                                              have q338 := Oom.fuse_right _ _ _ _ _ _ q337 q231 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q339 := Oom.fuse_left _ _ _ _ _ _ q338 q248 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q340 := Oom.fuse_cancel _ _ _ _ _ _ q339 q327 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.ofNat 1) (Int.ofNat 15) (Int.ofNat 16) rfl
                                                              have q345 := fun (q326 : Oom.Miss false q328 → False) (q329 : Oom.Miss true q204 → Oom.Miss true q331 → Oom.Miss true q251 → False) (q332 : Oom.Miss true q204)
                                                                (q333 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.ofNat 1) q248 (Oom.dot (Int.ofNat 1) q231 q203)))) (q334 : Oom.Miss true q251) => have q343 := (fun
                                                                (q336 : Oom.Holds false q328) => have q342 := (Oom.fuse_pos _ _ _ _ _ _ q341 rfl rfl rfl true _ q333 q336 :); (q329 q332 q342 q334 :) :);
                                                                (Oom.pivot _ _ (fun (q335 : Oom.Miss false q328) => q326 q335) q343 :)
                                                              have q346 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin q2))
                                                              have q347 := Oom.fuse_right _ _ _ _ _ _ q40 q231 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              let q348 := Oom.L (Nat.clog 2 q2)
                                                              have q349 := Oom.fuse_left _ _ _ _ _ _ q347 q348 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q350 := Oom.fuse_cancel _ _ _ _ _ _ q349 q327 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q351 := Oom.fuse_both _ _ _ _ _ _ q350 Oom.dotU (Int.ofNat 0) (Int.ofNat 15) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
                                                              let q353 := Oom.L (Nat.clog 2 c.r0 * shield 20000)
                                                              let q354 := Oom.L (Nat.clog 2 c.r0)
                                                              have q357 := fun (q352 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q353 (Oom.dot (Int.ofNat 1) (Oom.L (shield 20000)) (Oom.dot
                                                                (Int.ofNat 1) q354 Oom.dotZ))))) (q355 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q353 Oom.dotZ))) => And.left
                                                                (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q353 _ _ _ (@Oom.Order.step _ _ q354 _ _ _ rfl) rfl) q352) q355
                                                              have q358 := Oom.fuse_left _ _ _ _ _ _ q347 q354 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q359 := Oom.fuse_left _ _ _ _ _ _ q358 (Oom.L (shield 20000)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q360 := Oom.fuse_cancel _ _ _ _ _ _ q359 q353 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q361 := Oom.fuse_both _ _ _ _ _ _ q360 Oom.dotU (Int.ofNat 0) (Int.ofNat 15) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
                                                              have q362 := Oom.fuse_left _ _ _ _ _ _ q49 q231 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q363 := Oom.fuse_left _ _ _ _ _ _ q362 q354 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q364 := Oom.fuse_cancel _ _ _ _ _ _ q363 (Oom.L (shield 20000)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q365 := Oom.fuse_both _ _ _ _ _ _ q364 Oom.dotU (Int.negSucc 14) (Int.ofNat 15) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q366 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
                                                              have q367 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.R0))
                                                              let q368 := Oom.L (Nat.clog 2 (2 ^ c.R0))
                                                              have q369 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q368 (Oom.dot (Int.ofNat 1) q231 Oom.dotZ))) q367
                                                              have q370 := Oom.fuse_cancel _ _ _ _ _ _ q49 q231 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q371 := Oom.fuse_cancel _ _ _ _ _ _ q370 q368 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q372 := Oom.fuse_both _ _ _ _ _ _ q371 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q373 := Oom.fuse_pos _ _ _ _ _ _ q372 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q369
                                                              have q374 := Oom.fuse_left _ _ _ _ _ _ q347 q368 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q375 := Oom.fuse_cancel _ _ _ _ _ _ q374 q354 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q376 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q377 := Oom.fuse_neg _ _ _ _ _ _ q376 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q373
                                                              have q378 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q354 (Oom.dot (Int.ofNat 1) q368 Oom.dotZ)))) _
                                                                (Oom.Laws.L_leRow _ _ q366) q377
                                                              have q379 := Oom.fuse_cancel _ _ _ _ _ _ q370 q354 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q380 := Oom.fuse_both _ _ _ _ _ _ q379 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q381 := Oom.fuse_pos _ _ _ _ _ _ q380 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q378)
                                                              have q382 := Oom.fuse_pos _ _ _ _ _ _ q365 rfl rfl rfl true _ q381 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 20000 (shield_eq 20000) 15 (@Eq.refl Bool true)))
                                                              have q383 := Oom.fuse_neg _ _ _ _ _ _ q361 rfl rfl rfl false false q382
                                                              have q384 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 134)
                                                              have q385 := Oom.fuse_cancel _ _ _ _ _ _ q384 q231 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q386 := Oom.fuse_both _ _ _ _ _ _ q385 Oom.dotU (Int.negSucc 15) (Int.negSucc 117) (Int.negSucc 0) rfl
                                                              let q388 := Oom.L (shield 1000000000000000000 * c.M)
                                                              have q390 := fun (q387 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q231 (Oom.dot (Int.negSucc 0) q388 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                                (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q388 q231 _ _ rfl) q387)
                                                              let q392 := Oom.L c.M
                                                              have q396 := fun (q391 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q388 (Oom.dot (Int.negSucc 0) q392 (Oom.dot (Int.negSucc 0) (Oom.L
                                                                (shield 1000000000000000000)) Oom.dotZ))))) (q393 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))
                                                                (q394 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q392 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                                (@Oom.Order.ins _ q388 _ _ _ (@Oom.Order.step _ _ _ q392 _ _ rfl) rfl) q391) q393 q394
                                                              have q397 := Oom.fuse_left _ _ _ _ _ _ q40 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q398 := Oom.fuse_left _ _ _ _ _ _ q397 q392 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q399 := Oom.fuse_cancel _ _ _ _ _ _ q398 q388 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q400 := Oom.fuse_both _ _ _ _ _ _ q399 Oom.dotU (Int.ofNat 0) (Int.negSucc 117) (Int.ofNat 118) (@Eq.refl ℤ (Int.ofNat 118))
                                                              have q403 := fun (q401 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q392 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                                Oom.Laws.L_leRow _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q392 _ _ rfl) q401)
                                                              have q404 := Oom.fuse_cancel _ _ _ _ _ _ q397 q392 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q405 := Oom.fuse_both _ _ _ _ _ _ q404 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                                                              have q406 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q407 := Oom.fuse_both _ _ _ _ _ _ q406 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
                                                              have q408 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
                                                              have q409 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q408
                                                              have q410 := Oom.fuse_pos _ _ _ _ _ _ q407 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q409
                                                              have q411 := Oom.fuse_neg _ _ _ _ _ _ q405 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q410
                                                              have q412 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q403 q411)
                                                              have q413 := Oom.fuse_left _ _ _ _ _ _ q49 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q414 := Oom.fuse_cancel _ _ _ _ _ _ q413 q392 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q415 := Oom.fuse_both _ _ _ _ _ _ q414 Oom.dotU (Int.ofNat 118) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                                                              have q416 := Oom.fuse_pos _ _ _ _ _ _ q415 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q410 q412
                                                              have q417 := Oom.fuse_neg _ _ _ _ _ _ q400 rfl rfl rfl false false q416
                                                              have q418 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
                                                              have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
                                                              have q421 := Oom.fuse_pos _ _ _ _ _ _ q420 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q409
                                                              let q422 := Oom.dot (Int.negSucc 117) Oom.dotU (Oom.dot (Int.ofNat 1) q388 Oom.dotZ)
                                                              have q423 := Oom.FM.Forward.constImp (Oom.Miss false q422) _ q421
                                                              have q424 := Oom.fuse_cancel _ _ _ _ _ _ q418 q392 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q425 := Oom.fuse_both _ _ _ _ _ _ q424 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
                                                              have q426 := Oom.fuse_pos _ _ _ _ _ _ q425 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q412
                                                              have q427 := Oom.FM.Forward.constImp (Oom.Miss false q422) _ q426
                                                              have q428 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q396 q417 q423 q427)
                                                              have q429 := Oom.fuse_cancel _ _ _ _ _ _ q49 q388 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q430 := Oom.fuse_both _ _ _ _ _ _ q429 Oom.dotU (Int.ofNat 118) (Int.negSucc 117) (Int.ofNat 0) rfl
                                                              have q431 := Oom.fuse_pos _ _ _ _ _ _ q430 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q428
                                                              have q432 := Oom.fuse_left _ _ _ _ _ _ q40 q388 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q433 := Oom.fuse_cancel _ _ _ _ _ _ q432 q231 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q434 := Oom.fuse_both _ _ _ _ _ _ q433 Oom.dotU (Int.ofNat 0) (Int.negSucc 117) (Int.ofNat 118) (@Eq.refl ℤ (Int.ofNat 118))
                                                              have q435 := Oom.fuse_neg _ _ _ _ _ _ q434 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q431
                                                              have q436 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q390 q435)
                                                              have q437 := Oom.fuse_pos _ _ _ _ _ _ q386 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q436
                                                              have q438 := Oom.fuse_cancel _ _ _ _ _ _ q347 q353 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q439 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.negSucc 0) (Int.ofNat 15) (Int.negSucc 15) rfl
                                                              have q440 := Oom.fuse_neg _ _ _ _ _ _ q439 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q437
                                                              have q441 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q357 q383 q440)
                                                              have q442 := Oom.fuse_cancel _ _ _ _ _ _ q370 q353 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q443 := Oom.fuse_both _ _ _ _ _ _ q442 Oom.dotU (Int.negSucc 14) (Int.ofNat 15) (Int.ofNat 0) rfl
                                                              have q444 := Oom.fuse_pos _ _ _ _ _ _ q443 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q441
                                                              have q445 := Oom.fuse_left _ _ _ _ _ _ q347 q353 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              let q446 := Oom.L (Nat.clog 2 q275)
                                                              have q447 := Oom.fuse_cancel _ _ _ _ _ _ q445 q446 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q448 := Oom.fuse_both _ _ _ _ _ _ q447 Oom.dotU (Int.ofNat 0) (Int.ofNat 15) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
                                                              have q449 := Oom.fuse_neg _ _ _ _ _ _ q448 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q444
                                                              have q450 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q446 (Oom.dot (Int.ofNat 1) q353 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                                (@Oom.C.pow _ _)) q449
                                                              have q451 := Oom.fuse_cancel _ _ _ _ _ _ q370 q446 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q452 := Oom.fuse_both _ _ _ _ _ _ q451 Oom.dotU (Int.negSucc 14) (Int.ofNat 15) (Int.ofNat 0) rfl
                                                              have q453 := Oom.fuse_pos _ _ _ _ _ _ q452 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q450)
                                                              have q454 := Oom.fuse_left _ _ _ _ _ _ q347 q446 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q455 := Oom.fuse_cancel _ _ _ _ _ _ q454 q348 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q456 := Oom.fuse_both _ _ _ _ _ _ q455 Oom.dotU (Int.ofNat 0) (Int.ofNat 15) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
                                                              have q457 := Oom.fuse_neg _ _ _ _ _ _ q456 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q453
                                                              have q458 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q348 (Oom.dot (Int.ofNat 1) q446 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                                (@Oom.Push.cLog q2 q275 (Oom.eq_le q2 _ (@Eq.refl ℕ q275)))) q457
                                                              have q459 := Oom.fuse_cancel _ _ _ _ _ _ q370 q348 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q460 := Oom.fuse_both _ _ _ _ _ _ q459 Oom.dotU (Int.negSucc 14) (Int.ofNat 15) (Int.ofNat 0) rfl
                                                              have q461 := Oom.fuse_pos _ _ _ _ _ _ q460 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q458)
                                                              have q462 := Oom.fuse_neg _ _ _ _ _ _ q351 rfl rfl rfl false false q461
                                                              have q463 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q327 (Oom.dot (Int.ofNat 1) q348 Oom.dotZ)))) _ q346 q462
                                                              let q465 := Oom.L (Nat.clog 2 f.b)
                                                              let q466 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q465 q6)
                                                              have q473 := Oom.fuse_left _ _ _ _ _ _ q191 q21 (Int.negSucc 103999999999999999999999999999999999999999999999999999999)
                                                                (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
                                                              have q474 := Oom.fuse_left _ _ _ _ _ _ q473 q248 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q475 := Oom.fuse_cancel _ _ _ _ _ _ q474 q465 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q476 := Oom.fuse_both _ _ _ _ _ _ q475 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q480 := fun (q464 : Oom.Miss false q466 → False) (q467 : Oom.Miss true q204 → Oom.Miss true q331 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                                (Int.ofNat 1) q465 q330)) → False) (q468 : Oom.Miss true q204) (q469 : Oom.Miss true q331) (q470 : Oom.Miss true q251) => have q478 := (fun (q472 : Oom.Holds false q466) =>
                                                                have q477 := (Oom.fuse_pos _ _ _ _ _ _ q476 rfl rfl rfl true _ q470 q472 :); (q467 q468 q469 q477 :) :); (Oom.pivot _ _ (fun (q471 : Oom.Miss false q466) => q464 q471) q478 :)
                                                              have q481 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (@Focus.b_eq c f))
                                                              have q482 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two f.d))
                                                              have q483 := Oom.fuse_left _ _ _ _ _ _ q186 q169 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              let q484 := Oom.L (Nat.clog 2 (2 ^ f.d))
                                                              have q485 := Oom.fuse_cancel _ _ _ _ _ _ q483 q484 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q486 := Oom.fuse_both _ _ _ _ _ _ q485 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q487 := Oom.fuse_cancel _ _ _ _ _ _ q191 q169 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q488 := Oom.fuse_both _ _ _ _ _ _ q487 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q489 := Oom.fuse_pos _ _ _ _ _ _ q488 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q198)
                                                              have q490 := Oom.fuse_neg _ _ _ _ _ _ q486 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q489
                                                              have q491 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q484 (Oom.dot (Int.ofNat 1) q169 Oom.dotZ)))) _ q482 q490
                                                              have q492 := Oom.fuse_cancel _ _ _ _ _ _ q191 q484 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q493 := Oom.fuse_both _ _ _ _ _ _ q492 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q494 := Oom.fuse_pos _ _ _ _ _ _ q493 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q491)
                                                              have q495 := Oom.fuse_left _ _ _ _ _ _ q186 q484 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q496 := Oom.fuse_cancel _ _ _ _ _ _ q495 q465 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q497 := Oom.fuse_both _ _ _ _ _ _ q496 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q498 := Oom.fuse_neg _ _ _ _ _ _ q497 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q494
                                                              have q499 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q465 (Oom.dot (Int.ofNat 1) q484 Oom.dotZ)))) _
                                                                (Oom.Laws.L_leRow _ _ q481) q498
                                                              let q501 := Oom.L (width (Fin f.b))
                                                              let q502 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q501 (Oom.dot (Int.ofNat 1) q465 Oom.dotZ))
                                                              have q509 := Oom.fuse_left _ _ _ _ _ _ q337 q248 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q510 := Oom.fuse_right _ _ _ _ _ _ q509 q465 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q511 := Oom.fuse_cancel _ _ _ _ _ _ q510 q501 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q512 := Oom.fuse_both _ _ _ _ _ _ q511 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q516 := fun (q500 : Oom.Miss false q502 → False) (q503 : Oom.Miss true q204 → Oom.Miss true q331 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                                (Int.ofNat 1) q501 q330)) → False) (q504 : Oom.Miss true q204) (q505 : Oom.Miss true q331) (q506 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                                (Int.ofNat 1) q465 q330))) => have q514 := (fun (q508 : Oom.Holds false q502) => have q513 := (Oom.fuse_pos _ _ _ _ _ _ q512 rfl rfl rfl true _ q506 q508 :);
                                                                (q503 q504 q505 q513 :) :); (Oom.pivot _ _ (fun (q507 : Oom.Miss false q502) => q500 q507) q514 :)
                                                              have q517 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin f.b))
                                                              let q519 := width (Fin q2) + width (Fin f.b)
                                                              let q520 := Oom.L q519
                                                              let q521 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q520 q330)
                                                              have q529 := Oom.fuse_right _ _ _ _ _ _ q240 q21 (Int.negSucc 103999999999999999999999999999999999999999999999999999999)
                                                                (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
                                                              have q530 := Oom.fuse_right _ _ _ _ _ _ q529 q248 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q531 := Oom.fuse_left _ _ _ _ _ _ q530 q327 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q532 := Oom.fuse_cancel _ _ _ _ _ _ q531 q520 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q533 := Oom.fuse_both _ _ _ _ _ _ q532 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                              have q535 := Oom.fuse_left _ _ _ _ _ _ q530 q501 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q536 := Oom.fuse_cancel _ _ _ _ _ _ q535 q520 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q537 := Oom.fuse_both _ _ _ _ _ _ q536 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                              have q540 := fun (q518 : Oom.Miss true q521 → Oom.Miss true q204 → False) (q522 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q520 (Oom.dot
                                                                (Int.ofNat 1) q327 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q520 (Oom.dot (Int.ofNat 1) q501 Oom.dotZ))) → False)
                                                                (q523 : Oom.Miss true q204) (q524 : Oom.Miss true q331) (q525 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q501 q330))) => have q527 := (fun
                                                                (q526 : Oom.Miss true q521) => q518 q526 q523 :); have q539 := (fun (q528 : Oom.Holds true q521) =>
                                                                have q534 := (Oom.fuse_pos _ _ _ _ _ _ q533 rfl rfl rfl false _ q524 q528 :); have q538 := (Oom.fuse_pos _ _ _ _ _ _ q537 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                (@Eq.refl Bool true) false _ q525 q528 :); (q522 q534 q538 :) :); (Oom.pivot _ _ q527 q539 :)
                                                              let q542 := Oom.L (width (Fin q2 × Fin f.b))
                                                              let q543 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q542 (Oom.dot (Int.ofNat 1) q520 Oom.dotZ))
                                                              have q549 := Oom.fuse_right _ _ _ _ _ _ q509 q520 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q550 := Oom.fuse_cancel _ _ _ _ _ _ q549 q542 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q551 := Oom.fuse_both _ _ _ _ _ _ q550 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q555 := fun (q541 : Oom.Miss false q543 → False) (q544 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q542 q330)) → Oom.Miss true q204 → False)
                                                                (q545 : Oom.Miss true q521) (q546 : Oom.Miss true q204) => have q553 := (fun (q548 : Oom.Holds false q543) => have q552 := (Oom.fuse_pos _ _ _ _ _ _ q551 (@Eq.refl Bool true)
                                                                (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q545 q548 :); (q544 q552 q546 :) :); (Oom.pivot _ _ (fun (q547 : Oom.Miss false q543) => q541 q547) q553 :)
                                                              have q556 := @width_prod _ _ _ _ (@instFinitePinFin q2) (@instFinitePinFin f.b)
                                                              have q557 := Oom.Laws.L_leRow (width (Fin q2 × Fin f.b)) q519 (Oom.eq_le _ _ q556)
                                                              let q559 := Oom.L (Nat.card (Fin q2) * width (Fin q2 × Fin f.b))
                                                              let q560 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q559 q203)
                                                              have q566 := Oom.fuse_left _ _ _ _ _ _ q529 q248 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q567 := Oom.fuse_left _ _ _ _ _ _ q566 q542 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q568 := Oom.fuse_cancel _ _ _ _ _ _ q567 q559 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q569 := Oom.fuse_both _ _ _ _ _ _ q568 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q574 := fun (q558 : Oom.Miss true q560 → False) (q561 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q559 (Oom.dot (Int.ofNat 1) q542 (Oom.dot
                                                                (Int.ofNat 1) q248 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q559 Oom.dotZ)) → False) (q562 : Oom.Miss true (Oom.dot
                                                                (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q542 q330))) (q563 : Oom.Miss true q204) => have q572 := (fun (q565 : Oom.Holds true q560) =>
                                                                have q570 := (Oom.fuse_pos _ _ _ _ _ _ q569 rfl rfl rfl false _ q562 q565 :); (q561 q570 (@Oom.fuse_pos _ _ _ _ q560 q204 (@Oom.fuse_both _ _ _ _ _ q203
                                                                (@Oom.fuse_cancel _ _ _ _ q203 q203 q529 q559 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                (@Eq.refl Bool true) _ _ q563 q565) :) :); (Oom.pivot _ _ (fun (q564 : Oom.Miss true q560) => q558 q564) q572 :)
                                                              let q576 := Oom.L q3
                                                              let q577 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q576 (Oom.dot (Int.ofNat 1) q559 Oom.dotZ))
                                                              have q582 := Oom.fuse_right _ _ _ _ _ _ q337 q559 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q583 := Oom.fuse_cancel _ _ _ _ _ _ q582 q576 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q584 := Oom.fuse_both _ _ _ _ _ _ q583 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q588 := fun (q575 : Oom.Miss false q577 → False) (q578 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q576 q203)) → False)
                                                                (q579 : Oom.Miss true q560) => have q586 := (fun (q581 : Oom.Holds false q577) => have q585 := (Oom.fuse_pos _ _ _ _ _ _ q584 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                (@Eq.refl Bool true) true _ q579 q581 :); (q578 q585 :) :); (Oom.pivot _ _ (fun (q580 : Oom.Miss false q577) => q575 q580) q586 :)
                                                              have q589 := Oom.Laws.L_leRow _ _ (@Oom.eq_le q3 _ (@width_fun _ _ _ (@Finite.of_fintype _ _) (@instFinitePinProd _ _ _ _ (@instFinitePinFin q2) (@instFinitePinFin f.b))))
                                                              have q593 := Oom.fuse_right _ _ _ _ _ _ q40 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q594 := Oom.fuse_right _ _ _ _ _ _ q593 q21 (Int.negSucc 103999999999999999999999999999999999999999999999999999999)
                                                                (Int.ofNat 104000000000000000000000000000000000000000000000000000000) rfl
                                                              have q595 := Oom.fuse_left _ _ _ _ _ _ q594 (Oom.L f.w) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                              have q596 := Oom.fuse_cancel _ _ _ _ _ _ q595 q576 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q597 := Oom.fuse_both _ _ _ _ _ _ q596 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q598 := Oom.fuse_cancel _ _ _ _ _ _ q49 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q599 := Oom.fuse_cancel _ _ _ _ _ _ q598 q21 (Int.ofNat 104000000000000000000000000000000000000000000000000000000)
                                                                (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
                                                              have q600 := Oom.fuse_cancel _ _ _ _ _ _ q599 (Oom.L f.w) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q601 := Oom.fuse_both _ _ _ _ _ _ q600 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              let q603 := c.s ^ shield 104
                                                              let q604 := Oom.L (f.d * q603)
                                                              have q606 := fun (q602 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L f.w) (Oom.dot (Int.negSucc 0) q604 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                                (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@Focus.w_eq c f))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q604 _ _ _ rfl) q602)
                                                              let q608 := Oom.L q603
                                                              have q612 := fun (q607 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q604 (Oom.dot (Int.negSucc 0) q608 (Oom.dot (Int.negSucc 0) q169 Oom.dotZ)))))
                                                                (q609 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q169 Oom.dotZ))) (q610 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                                (Int.negSucc 0) q608 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q604 _ _ _
                                                                (@Oom.Order.step _ _ q169 q608 _ _ rfl) rfl) q607) q609 q610
                                                              have q613 := Oom.fuse_left _ _ _ _ _ _ q594 q169 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q614 := Oom.fuse_left _ _ _ _ _ _ q613 q608 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                              have q615 := Oom.fuse_cancel _ _ _ _ _ _ q614 q604 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q616 := Oom.fuse_both _ _ _ _ _ _ q615 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q617 := Oom.fuse_cancel _ _ _ _ _ _ q79 q21 (Int.ofNat 104000000000000000000000000000000000000000000000000000000)
                                                                (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
                                                              have q618 := Oom.fuse_left _ _ _ _ _ _ q617 q169 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                              have q619 := Oom.fuse_cancel _ _ _ _ _ _ q618 q608 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q620 := Oom.fuse_both _ _ _ _ _ _ q619 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q622 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.binary c f))
                                                              have q624 := fun (q621 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q169 (Oom.dot (Int.negSucc 0) q187 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q622
                                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q187 q169 _ _ rfl) q621)
                                                              have q625 := Oom.fuse_left _ _ _ _ _ _ q593 q187 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q626 := Oom.fuse_cancel _ _ _ _ _ _ q625 q169 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q627 := Oom.fuse_both _ _ _ _ _ _ q626 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q628 := Oom.fuse_cancel _ _ _ _ _ _ q598 q187 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q629 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q630 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ f.bits :))
                                                              have q631 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q187 q9)) q630
                                                              have q632 := Oom.fuse_pos _ _ _ _ _ _ q629 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q631
                                                              have q633 := Oom.fuse_neg _ _ _ _ _ _ q627 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q632
                                                              have q634 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q624 q633)
                                                              have q635 := Oom.fuse_cancel _ _ _ _ _ _ q598 q169 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q636 := Oom.fuse_both _ _ _ _ _ _ q635 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q637 := Oom.fuse_pos _ _ _ _ _ _ q636 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q634
                                                              have q638 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q603) _ (shield_eq 104) (@Eq.refl Bool true)
                                                              have q639 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 104)
                                                              have q640 := Oom.fuse_right _ _ _ _ _ _ q639 q21 (Int.negSucc 103999999999999999999999999999999999999999999999999999999)
                                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                                              have q641 := Oom.fuse_left _ _ _ _ _ _ q640 q73 (Int.negSucc 103) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 103))
                                                              have q642 := Oom.fuse_cancel _ _ _ _ _ _ q641 q608 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q643 := Oom.fuse_both _ _ _ _ _ _ q642 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q644 := Oom.fuse_neg _ _ _ _ _ _ q643 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ q74 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q147 q73 _ _ (@Eq.refl ℤ
                                                                (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ q74
                                                                (Oom.FM.Forward.lift1 _ _ q90 q167)))
                                                              have q645 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q608 (Oom.dot (Int.negSucc 103) q73 Oom.dotZ)))) _ q638 q644
                                                              have q646 := Oom.fuse_pos _ _ _ _ _ _ q620 rfl rfl rfl true _ q637 (Oom.FM.Forward.toHolds _ _ q645)
                                                              have q647 := Oom.fuse_neg _ _ _ _ _ _ q616 rfl rfl rfl false false q646
                                                              have q648 := Oom.fuse_cancel _ _ _ _ _ _ q240 q169 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q649 := Oom.fuse_both _ _ _ _ _ _ q648 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                              have q650 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                              have q651 := Oom.fuse_pos _ _ _ _ _ _ q650 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor _))
                                                              have q652 := Oom.fuse_pos _ _ _ _ _ _ q649 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q651 q634
                                                              let q653 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q604 q203)
                                                              have q654 := Oom.FM.Forward.constImp (Oom.Miss false q653) _ q652
                                                              have q655 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000)
                                                                (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                              have q656 := Oom.fuse_cancel _ _ _ _ _ _ q655 q21 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q657 := Oom.fuse_both _ _ _ _ _ _ q656 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q212
                                                              have q658 := Oom.fuse_pos _ _ _ _ _ _ q657 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q306
                                                              have q659 := Oom.fuse_right _ _ _ _ _ _ q49 q21 (Int.negSucc 103999999999999999999999999999999999999999999999999999999)
                                                                (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
                                                              have q660 := Oom.fuse_cancel _ _ _ _ _ _ q659 q608 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q661 := Oom.fuse_both _ _ _ _ _ _ q660 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                              have q662 := Oom.fuse_pos _ _ _ _ _ _ q661 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q658 (Oom.FM.Forward.toHolds _ _ q645)
                                                              have q663 := Oom.FM.Forward.constImp (Oom.Miss false q653) _ q662
                                                              have q664 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q612 q647 q654 q663)
                                                              have q665 := Oom.fuse_cancel _ _ _ _ _ _ q599 q604 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q666 := Oom.fuse_both _ _ _ _ _ _ q665 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q667 := Oom.fuse_pos _ _ _ _ _ _ q666 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q664
                                                              have q668 := Oom.fuse_left _ _ _ _ _ _ q594 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q669 := Oom.fuse_cancel _ _ _ _ _ _ q668 (Oom.L f.w) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q670 := Oom.fuse_both _ _ _ _ _ _ q669 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q671 := Oom.fuse_neg _ _ _ _ _ _ q670 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q667
                                                              have q672 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q606 q671)
                                                              have q673 := Oom.fuse_pos _ _ _ _ _ _ q601 rfl rfl rfl true _ Oom.miss_zero q672
                                                              have q674 := Oom.fuse_neg _ _ _ _ _ _ q597 rfl rfl rfl true true q673
                                                              have q679 := fun (q676 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q559 (Oom.dot (Int.ofNat 1) q542 (Oom.dot (Int.ofNat 1) q248 Oom.dotZ)))))
                                                                (q677 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q559 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                                (@Oom.Order.ins _ q559 _ _ _ (@Oom.Order.step _ _ q248 q542 _ _ rfl) rfl) q676) q677
                                                              have q681 := @And.left (Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q520 (Oom.dot 1 q327 Oom.dotZ))) → Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q520
                                                                (Oom.dot 1 q501 Oom.dotZ))) → False) ((Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q520 (Oom.dot 1 q327 Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU
                                                                (Oom.dot 1 q501 Oom.dotZ)) → False) ∧ (Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q520 (Oom.dot 1 q501 Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU
                                                                (Oom.dot 1 q327 Oom.dotZ)) → False)) (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q519))
                                                              have q684 := Oom.fuse_cancel _ _ _ _ _ _ q287 q231 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q685 := Oom.fuse_both _ _ _ _ _ _ q684 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q686 := Oom.fuse_neg _ _ _ _ _ _ q685 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q295
                                                              have q687 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q231 q297))) _ (Oom.Laws.L_leRow _ _ (Scale.R0_upper c)) q686
                                                              have q690 := fun (q1 : Nat.lt f.w q3) => have q592 := (fun (q590 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q576 (Oom.dot (Int.negSucc 0)
                                                                (Oom.L f.w) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q576 _ _ rfl) q590) :);
                                                                have q675 := (Oom.combine _ _ _ q588 q589 (Oom.FM.Forward.lift1 _ _ q592 q674) :); have q680 := (Oom.combine _ _ _ q555 q557 (Oom.combine _ _ _ q574 q675 q679) :);
                                                                have q682 := (Oom.combine _ _ _ q516 q517 (Oom.combine _ _ _ q540 q680 q681) :); have q683 := (Oom.combine _ _ _ q345 q463 (Oom.combine _ _ _ q480 q499 q682) :);
                                                                have q688 := (Oom.combine _ _ _ q246 (Oom.combine _ _ _ q269 q325 q683) q687 :); have q689 := (Oom.combine _ _ _ q229 (Oom.FM.Forward.lift1 _ _ q39 q71) q688 :);
                                                                (Oom.combine _ _ _ q19 q200 q689 :)
                                                              exact Nat.le_of_not_gt q690)

abbrev Index (c : Scale) := Unit ⊕ Batch c

variable [PairAPI] (want : Address f → Prop)

/-- At sender: packed address per original chunk. Same as `route`,
but using unpack to make the gates calculation easy. -/
def target := unpack want (linear f).symm

def route : Equiv.Perm (Address f) :=
  (compact want).trans (linear f).symm

def prepared (S : Words f) : Words f :=
  let chunks := pack want S
  fun p => chunks (linear f p)

/-- `tag`: receiving slot to sending slot. Witness `a`: packed address
at sender of each receiving chunk. Certificate via one call (letter)
plus posting by those addresses, for active batches only. -/
def sparse (tag : Slot f → Slot f) (S R : Words f) (a : Map f) :
    Index c → Query f.b f.w :=
  let goals := target f want
  let q := letter (letter_width f) tag (fun i j => a (j, i)) (fun i j => goals (j, i))
  let m := pop want
  concat (fun _ => q) (post f a (prepared f want S) R (active m f.b))

set_option maxHeartbeats 4000000 in
lemma sparse_gates :
    Gates (fun p : _ × _ × _ × _ × _ =>
      sparse f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (f.hop * c.S ^ ⌜20000⌝) := by
  unfold sparse target prepared
  (suffices q0 : OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + compactCost (Address f) (Address f) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin f.b) => (tally fun (i : Batch c) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat
     (nat_lit 0)) + tally fun (i : Fin f.b) => (tally fun (i : Batch c) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0) + let m : (Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f → ℕ := fun (s : (Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f) => pop s.1; OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 4096) * Nat.card (Address f) * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) (Nat.card (Address f))) + ((tally fun (i : Unit) => OfNat.ofNat (nat_lit 0)) + (OfNat.ofNat (nat_lit 0) + ((OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + compactCost (Address f) (Bits f.w) + tally fun (i : Address f) => OfNat.ofNat (nat_lit 0)) + (OfNat.ofNat (nat_lit 0) + tally fun (i : Fin (count c)) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f) => f.b * i.val) (span fun (s : (Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f) =>
     m s))) + Focus.hop f * c.S ^ shield (OfNat.ofNat (nat_lit 10000))) + OfNat.ofNat (nat_lit 0))) ≤ Focus.hop f * c.S ^ shield (OfNat.ofNat (nat_lit 20000)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q1 := @Finite.of_fintype (Batch c) (Fin.fintype (count c))
      have q2 := @Finite.instProd _ _ q1 (@Finite.of_fintype (Slot f) (Fin.fintype f.b))
      have q3 := @instFinitePinProd _ _ _ _ (@instFinitePinFin (count c)) (@instFinitePinFin f.b)
      have q4 := @Cost.own ((Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f) instBusProd
      have q5 := @Cost.const ((Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f) (Fin (Nat.card (Address f)) → Address f) instBusForall (Deck.own ((Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f))
        (DFunLike.coe (Equiv.symm (linear f)))
      have q6 := Cost.pair (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q4) q5
      have q9 := @Cost.weaken _ _ _ (Address f → Address f) _ instBusForall _ (fun s => s) q4 (fun s => unpack s.1 (DFunLike.coe (Equiv.symm (linear f))))
      have q13 := @instFinitePinForall _ _ _ q1 (fun (q12 : Batch c) => q3)
      have q15 := fun (q7 : Fin f.b) => have q11 := (fun (q8 : Batch c) => Cost.eval (Cost.snd (Cost.snd (Cost.snd (Cost.snd q9)))) (q8, q7) :); (Cost.map (@Cost.lam _ _ _ q1 _ _ _ _ q11) (@Gates.enc_zero _ _ _ q13 (@letter_width c f)) :)
      have q16 := @Cost.lam _ _ _ (@Finite.of_fintype (Fin f.b) (Fin.fintype f.b)) _ _ _ _ q15
      have q19 := @Cost.last ((Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f) (Address f → Address f) instBusForall (Deck.own ((Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f)) (fun s => unpack s.1
        (DFunLike.coe (Equiv.symm (linear f))))
      have q22 := fun (q17 : Fin f.b) => have q20 := (@Cost.lam _ _ _ q1 _ _ _ _ (fun (q18 : Batch c) => Cost.eval q19 (q18, q17)) :); (Cost.map q20 (@Gates.enc_zero _ _ _ q13 (@letter_width c f)) :)
      have q23 := @Cost.lam _ _ _ (@Finite.of_fintype (Fin f.b) (Fin.fintype f.b)) _ _ _ _ q22
      have q24 := Cost.pair (Cost.fst (Cost.snd q9)) (Cost.pair q16 q23)
      have q25 := Cost.map (Cost.map q24 (@Call.bus_mk f.b f.w)) (@Gates.someOpt (Call f.b f.w) Call.bus)
      have q27 := @letter_width c f
      have q28 := @Cost.last ((Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f) (Query f.b f.w) instBusOption (Deck.add (Deck.own ((Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f)) fun s => unpack s.1
        (DFunLike.coe (Equiv.symm (linear f)))) (fun s => letter q27 s.2.1 (fun i j => s.2.2.2.2 (j, i)) fun i j => (fun s => unpack s.1 (DFunLike.coe (Equiv.symm (linear f)))) s (j, i))
      have q29 := @Cost.weaken _ _ _ ℕ _ instBusNat _ _ q28 (fun s => pop s.1)
      have q30 := @Cost.lam _ _ _ (@Finite.of_fintype Unit PUnit.fintype) _ _ _ _ (fun (q26 : Unit) => q29)
      have q31 := @Cost.weaken _ _ _ (Query f.b f.w) _ instBusOption _ _ q9 (fun s => letter q27 s.2.1 (fun i j => s.2.2.2.2 (j, i)) fun i j => (fun s => unpack s.1 (DFunLike.coe (Equiv.symm (linear f)))) s (j, i))
      have q32 := @Cost.weaken _ _ _ ℕ _ instBusNat _ _ q31 (fun s => pop s.1)
      have q34 := @instFinitePinForall _ _ _ (@Finite.of_fintype (Fin f.w) (Fin.fintype f.w)) (fun (q33 : Fin f.w) => instFinitePinBool)
      have q35 := Cost.map (@Cost.pair _ _ _ _ _ _ _ _ _ _ (@Cost.fst _ _ _ _ _ _ _ _ q32) (@Cost.fst _ _ _ _ _ _ _ _ (Cost.snd (Cost.snd q32)))) (@pack_gates _ _ q2 qi1 _ q34)
      have q37 := @Cost.last ((Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f) (Fin (Nat.card (Address f)) → Bits f.w) instBusForall (Deck.add (Deck.add (Deck.add (Deck.own
        ((Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f)) fun s => unpack s.1 (DFunLike.coe (Equiv.symm (linear f)))) fun s => letter q27 s.2.1 (fun i j => s.2.2.2.2 (j, i)) fun i j => (fun s => unpack s.1 (DFunLike.coe
        (Equiv.symm (linear f)))) s (j, i)) fun s => pop s.1) (fun s => pack s.1 s.2.2.1)
      have q38 := fun (q36 : Address f) => Cost.eval q37 (DFunLike.coe (linear f) q36)
      have q39 := @Finite.of_fintype (Fin (count c)) (Fin.fintype (count c))
      have q42 := @Pi.finite _ _ q2 (fun (q41 : Address f) => Prop.instFinite)
      have q44 := fun (q43 : Slot f) => @Finite.of_fintype (Slot f) (Fin.fintype f.b)
      have q45 := @Pi.finite _ _ (@Finite.of_fintype (Slot f) (Fin.fintype f.b)) q44
      have q48 := @Pi.finite _ _ (@Finite.of_fintype (Fin f.w) (Fin.fintype f.w)) (fun (q47 : Fin f.w) => Bool.instFinite)
      have q50 := @Finite.instProd _ _ (@Pi.finite _ _ q2 (fun (q46 : Address f) => q48)) (@Pi.finite _ _ q2 (fun (q49 : Address f) => q2))
      have q51 := @Finite.instProd _ _ (@Pi.finite _ _ q2 (fun (q46 : Address f) => q48)) q50
      have q52 := @Finite.instProd _ _ q42 (@Finite.instProd _ _ q45 q51)
      have q54 := @Cost.last ((Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f) ℕ instBusNat (Deck.add (Deck.add (Deck.own ((Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f)) fun s => unpack s.1
        (DFunLike.coe (Equiv.symm (linear f)))) fun s => letter q27 s.2.1 (fun i j => s.2.2.2.2 (j, i)) fun i j => (fun s => unpack s.1 (DFunLike.coe (Equiv.symm (linear f)))) s (j, i)) (fun s => pop s.1)
      have q55 := fun (q40 : Fin (count c)) => have q53 := (@Cost.const ((Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f) ℕ instBusNat (Deck.add (Deck.add (Deck.add (Deck.own
        ((Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f)) fun s => unpack s.1 (DFunLike.coe (Equiv.symm (linear f)))) fun s => letter q27 s.2.1 (fun i j => s.2.2.2.2 (j, i)) fun i j => (fun s => unpack s.1 (DFunLike.coe
        (Equiv.symm (linear f)))) s (j, i)) fun s => pop s.1) (f.b * q40.val) :); (@Cost.ltNat _ _ _ _ _ _ q52 q53 q54 :)
      have q56 := Cost.fst (Cost.snd (Cost.snd (Cost.snd q32)))
      have q57 := @Cost.lam _ _ _ q39 _ _ _ _ q55
      have q58 := @Cost.pair _ _ _ _ _ _ _ _ _ (fun s => active ((fun s => pop s.1) s) f.b) q56 q57
      have q59 := Cost.pair (Cost.bind q35 (@Cost.lam _ _ _ q2 _ _ _ _ q38)) q58
      have q60 := Cost.pair (Cost.snd (Cost.snd (Cost.snd (Cost.snd q32)))) q59
      have q61 := Cost.pair q30 (Cost.map q60 (@post_gates c f qi1))
      have q62 := @weld_gates _ _ (@Finite.of_fintype Unit PUnit.fintype) q1 (fun x => Query f.b f.w) (fun i => instBusOption)
      have q63 := @Cost.bind _ _ _ _ _ _ _ _ _ (fun s => concat (fun x => (fun s => letter q27 s.2.1 (fun i j => s.2.2.2.2 (j, i)) fun i j => (fun s => unpack s.1 (DFunLike.coe (Equiv.symm (linear f)))) s (j, i)) s) (post f s.2.2.2.2
        (have chunks := pack s.1 s.2.2.1; fun p => chunks (DFunLike.coe (linear f) p)) s.2.2.2.1 (active ((fun s => pop s.1) s) f.b))) (@Cost.map _ _ _ _ ℕ _ _ _ _ _ (@Cost.fst _ _ _ _ _ _ _ _ (@Cost.weaken _ _ _ _ _ _ _ _ q9 _))
        (@pop_gates _ q2)) (Cost.map q61 q62)
      have q64 := @Finite.of_fintype (Fin f.b) (Fin.fintype f.b)
      have q65 := @Finite.of_fintype Unit PUnit.fintype
      have q66 := @Cost.bind ((Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f) (((OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin f.b) => (tally fun (i : Batch c) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat
        (nat_lit 0)) + tally fun (i : Fin f.b) => (tally fun (i : Batch c) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) : ℕ) :)
        (((let m : (Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f → ℕ := fun (s : (Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f) => pop s.1; OfNat.ofNat (nat_lit 0) + OfNat.ofNat
        (nat_lit 4096) * Nat.card (Address f) * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) (Nat.card (Address f))) + ((tally fun (i : Unit) => OfNat.ofNat (nat_lit 0)) + (OfNat.ofNat (nat_lit 0) + ((OfNat.ofNat
        (nat_lit 0) + OfNat.ofNat (nat_lit 0) + compactCost (Address f) (Bits f.w) + tally fun (i : Address f) => OfNat.ofNat (nat_lit 0)) + (OfNat.ofNat (nat_lit 0) + tally fun (i : Fin (count c)) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat
        (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f) => f.b * i.val) (span fun (s : (Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f) =>
        m s))) + Focus.hop f * c.S ^ shield (OfNat.ofNat (nat_lit 10000))) + OfNat.ofNat (nat_lit 0)) :) : ℕ) :) (Query f.b f.w) (Index c → Query f.b f.w) _ _ (((Deck.add (Deck.own
        ((Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f)) fun s => unpack s.1 (DFunLike.coe (Equiv.symm (linear f)))) : (Deck ((Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f))) :) (((fun s =>
        letter q27 s.2.1 (fun i j => s.2.2.2.2 (j, i)) fun i j => (fun s => unpack s.1 (DFunLike.coe (Equiv.symm (linear f)))) s (j, i)) : ((Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f → Query f.b f.w)) :) (((fun s =>
        have m := pop s.1; concat (fun x => (fun s => letter q27 s.2.1 (fun i j => s.2.2.2.2 (j, i)) fun i j => (fun s => unpack s.1 (DFunLike.coe (Equiv.symm (linear f)))) s (j, i)) s) (post f s.2.2.2.2 (have chunks := pack s.1 s.2.2.1;
        fun p => chunks (DFunLike.coe (linear f) p)) s.2.2.2.1 (active m f.b))) : ((Address f → Prop) × (Slot f → Slot f) × Words f × Words f × Map f → Unit ⊕ Batch c → Query f.b f.w)) :) q25 q63
      have q67 := Cost.bind (Cost.map q6 (@unpack_gates _ _ q2 qi1 _ q3)) q66
      exact Cost.le q67 q0))
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Focus.hop f * c.S ^ shield 20000
   let q3 := count c
   let q4 := compactCost (Fin q3 × Fin f.b) (Fin q3 × Fin f.b)
   let q5 := 0 + 0 + q4
   have q6 := @Finite.of_fintype (Fin f.b) (Fin.fintype f.b)
   have q7 := @Finite.of_fintype (Fin q3) (Fin.fintype q3)
   let q8 := tally fun (i : Fin q3) => OfNat.ofNat (nat_lit 0)
   let q9 := tally fun (i : Fin f.b) => q8 + OfNat.ofNat (nat_lit 0)
   let q10 := q9 + q9
   let q11 := 0 + q10
   let q12 := q11 + 0
   let q13 := q12 + 0
   let q14 := Nat.card (Fin q3 × Fin f.b)
   let q15 := 4096 * q14
   let q16 := Nat.clog 2 q14
   let q17 := 1 + q16
   let q18 := q15 * q17
   let q19 := 0 + q18
   have q20 := @Finite.of_fintype Unit PUnit.fintype
   let q21 := compactCost (Fin q3 × Fin f.b) (Fin f.w → Bool)
   let q22 := 0 + 0 + q21
   have q23 := @Finite.instProd _ _ q7 q6
   let q24 := q22 + tally fun (i : Fin q3 × Fin f.b) => OfNat.ofNat (nat_lit 0)
   let q25 := span fun (s : (Fin q3 × Fin f.b → Prop) × (Fin f.b → Fin f.b) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => pop s.1
   let q26 := tally fun (i : Fin q3) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun
     (s : (Fin q3 × Fin f.b → Prop) × (Fin f.b → Fin f.b) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => f.b * i.val) q25
   let q27 := 0 + q26
   let q28 := q24 + q27
   let q29 := 0 + q28
   let q30 := Focus.hop f * c.S ^ shield 10000
   let q31 := q29 + q30
   let q32 := (tally fun (i : Unit) => OfNat.ofNat (nat_lit 0)) + q31
   let q33 := q32 + 0
   let q34 := q19 + q33
   let q35 := q13 + q34
   let q36 := q5 + q35
   let q38 := 2 ^ f.bits
   let q39 := Oom.dot (Int.ofNat 1) (Oom.V q38) Oom.dotZ
   let q40 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU q39
   let q42 := Oom.dot (Int.negSucc 0) (Oom.V q38) Oom.dotZ
   have q45 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000104000000000000019999999999999999999999999999999999979999999999999999999999999999999999999990)
   have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.V q38) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q47 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000104000000000000019999999999999999999999999999999999979999999999999999999999999999999999999989)
   have q48 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.negSucc 104000000000000019999999999999999999999999999999999979999999999999999999999999999999999999989)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q47
   have q52 := fun (q37 : Oom.Miss false q40 → False) (q41 : Oom.Miss true (Oom.dot (Int.negSucc 104000000000000019999999999999999999999999999999999979999999999999999999999999999999999999989) Oom.dotU q42) → False) => have q50 := (fun
     (q44 : Oom.Holds false q40) => have q49 := (Oom.fuse_pos _ _ _ _ _ _ q48 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q44 :); (q41 q49 :) :);
     (Oom.pivot _ _ (fun (q43 : Oom.Miss false q40) => q37 q43) q50 :)
   let q54 := Oom.V c.R0
   let q55 := Oom.dot (Int.ofNat 1) q54 Oom.dotZ
   let q56 := Oom.dot (Int.negSucc 999999999999999999999999999999999999) Oom.dotU q55
   have q61 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q62 := Oom.fuse_left _ _ _ _ _ _ q61 (Oom.V q38) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 q54 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q64 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q65 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q64
   have q69 := fun (q53 : Oom.Miss false q56 → False) (q57 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q54 q39)) → False) (q58 : Oom.Miss false q40) => have q67 := (fun
     (q60 : Oom.Holds false q56) => have q66 := (Oom.fuse_pos _ _ _ _ _ _ q65 rfl rfl rfl false _ q58 q60 :); (q57 q66 :) :); (Oom.pivot _ _ (fun (q59 : Oom.Miss false q56) => q53 q59) q67 :)
   let q71 := Oom.V (shield 1000000000000000000 * c.M)
   have q73 := fun (q70 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q54 (Oom.dot (Int.negSucc 0) q71 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q71 q54 _ _ rfl) q70)
   have q74 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q75 := Oom.fuse_left _ _ _ _ _ _ q74 q71 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q76 := Oom.fuse_cancel _ _ _ _ _ _ q75 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q77 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
   have q78 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q77
   have q79 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
   have q80 := Oom.fuse_left _ _ _ _ _ _ q79 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 q71 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q77
   have q83 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
   have q88 := fun (q86 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q86)
   have q89 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
   have q90 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q89)
   have q91 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
   have q93 := Oom.fuse_pos _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q90
   have q94 := Oom.fuse_left _ _ _ _ _ _ q74 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
   have q97 := Oom.fuse_neg _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q93
   have q98 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q88 q97)
   have q99 := Oom.fuse_pos _ _ _ _ _ _ q85 rfl rfl rfl true _ Oom.miss_zero q98
   have q100 := Oom.fuse_neg _ _ _ _ _ _ q82 rfl rfl rfl false false q99
   have q101 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q71 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (@shield_eq _)) q100
   have q102 := Oom.fuse_cancel _ _ _ _ _ _ q83 q71 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
   have q104 := Oom.fuse_pos _ _ _ _ _ _ q103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q101)
   have q105 := Oom.fuse_neg _ _ _ _ _ _ q78 rfl rfl rfl false false q104
   let q107 := Oom.V c.dS
   let q108 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q107 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q54 Oom.dotZ))
   have q113 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q114 := Oom.fuse_left _ _ _ _ _ _ q113 (Oom.V q38) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q115 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q116 := Oom.fuse_right _ _ _ _ _ _ q114 q54 (Int.negSucc 999999999999999999999999999999999999)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q115
   have q117 := Oom.fuse_cancel _ _ _ _ _ _ q116 q107 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q122 := fun (q106 : Oom.Miss false q108 → False) (q109 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q107 q39)) → False) (q110 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q54 q39))) => have q120 := (fun (q112 : Oom.Holds false q108) =>
     have q119 := (Oom.fuse_pos _ _ _ _ _ _ q118 rfl rfl rfl false _ q110 q112 :); (q109 q119 :) :); (Oom.pivot _ _ (fun (q111 : Oom.Miss false q108) => q106 q111) q120 :)
   let q124 := Oom.V (shield 1000000000000000000 * c.R)
   have q126 := fun (q123 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q107 (Oom.dot (Int.negSucc 0) q124 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q124 q107 _ _ rfl) q123)
   have q127 := Oom.fuse_right _ _ _ _ _ _ q74 q54 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q128 := Oom.fuse_left _ _ _ _ _ _ q127 q124 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q129 := Oom.fuse_cancel _ _ _ _ _ _ q128 q107 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q131 := Oom.fuse_right _ _ _ _ _ _ q79 q54 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q132 := Oom.fuse_left _ _ _ _ _ _ q131 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q133 := Oom.fuse_cancel _ _ _ _ _ _ q132 q124 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q137 := fun (q135 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.R0)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q135)
   have q138 := Oom.fuse_right _ _ _ _ _ _ q74 q54 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q139 := Oom.fuse_left _ _ _ _ _ _ q138 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q142 := Oom.fuse_cancel _ _ _ _ _ _ q83 q54 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q143 := Oom.fuse_cancel _ _ _ _ _ _ q142 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q145 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R0)) (Oom.dot (Int.negSucc 999999999999999999) q54 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q146 := Oom.fuse_pos _ _ _ _ _ _ q144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q145
   have q147 := Oom.fuse_neg _ _ _ _ _ _ q141 rfl rfl rfl false false q146
   have q148 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q137 q147)
   have q149 := Oom.fuse_cancel _ _ _ _ _ _ q142 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q150 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q151 := Oom.fuse_pos _ _ _ _ _ _ q150 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q148
   have q152 := Oom.fuse_neg _ _ _ _ _ _ q134 rfl rfl rfl false false q151
   have q153 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q124 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q152
   have q154 := Oom.fuse_cancel _ _ _ _ _ _ q83 q54 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
   have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 q124 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q157 := Oom.fuse_pos _ _ _ _ _ _ q156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q153)
   have q158 := Oom.fuse_neg _ _ _ _ _ _ q130 rfl rfl rfl false false q157
   let q160 := Oom.V c.S
   let q161 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q160 (Oom.dot (Int.negSucc 999999999999999999) q107 Oom.dotZ))
   have q166 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q167 := Oom.fuse_left _ _ _ _ _ _ q166 (Oom.V q38) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q168 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q169 := Oom.fuse_right _ _ _ _ _ _ q167 q107 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q168
   have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 q160 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q175 := fun (q159 : Oom.Miss false q161 → False) (q162 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q160 q39)) → False)
     (q163 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q107 q39))) => have q173 := (fun (q165 : Oom.Holds false q161) =>
     have q172 := (Oom.fuse_pos _ _ _ _ _ _ q171 rfl rfl rfl false _ q163 q165 :); (q162 q172 :) :); (Oom.pivot _ _ (fun (q164 : Oom.Miss false q161) => q159 q164) q173 :)
   have q178 := fun (q176 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q160 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dS)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q160 _ _ rfl) q176)
   have q179 := Oom.fuse_right _ _ _ _ _ _ q74 q107 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q180 := Oom.fuse_left _ _ _ _ _ _ q179 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 q160 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q183 := Oom.fuse_cancel _ _ _ _ _ _ q83 q107 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q184 := Oom.fuse_cancel _ _ _ _ _ _ q183 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q185 := Oom.fuse_both _ _ _ _ _ _ q184 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q186 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dS)) (Oom.dot (Int.negSucc 999999999999999999) q107 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q187 := Oom.fuse_pos _ _ _ _ _ _ q185 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q186
   have q188 := Oom.fuse_neg _ _ _ _ _ _ q182 rfl rfl rfl false false q187
   let q190 := Oom.V c.dp
   let q191 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q190 (Oom.dot (Int.negSucc 999999999999999999) q160 Oom.dotZ))
   have q196 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q197 := Oom.fuse_left _ _ _ _ _ _ q196 (Oom.V q38) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q198 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
   have q199 := Oom.fuse_right _ _ _ _ _ _ q197 q160 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q198
   have q200 := Oom.fuse_cancel _ _ _ _ _ _ q199 q190 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q201 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q205 := fun (q189 : Oom.Miss false q191 → False) (q192 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) q190 q39)) → False) (q193 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q160 q39))) => have q203 := (fun (q195 : Oom.Holds false q191) =>
     have q202 := (Oom.fuse_pos _ _ _ _ _ _ q201 rfl rfl rfl false _ q193 q195 :); (q192 q202 :) :); (Oom.pivot _ _ (fun (q194 : Oom.Miss false q191) => q189 q194) q203 :)
   have q208 := fun (q206 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q190 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q190 _ _ rfl) q206)
   have q209 := Oom.fuse_right _ _ _ _ _ _ q74 q160 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q210 := Oom.fuse_left _ _ _ _ _ _ q209 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 q190 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q213 := Oom.fuse_cancel _ _ _ _ _ _ q83 q160 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q214 := Oom.fuse_cancel _ _ _ _ _ _ q213 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q216 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q160 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q217 := Oom.fuse_pos _ _ _ _ _ _ q215 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q216
   have q218 := Oom.fuse_neg _ _ _ _ _ _ q212 rfl rfl rfl false false q217
   let q220 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.s) (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) q190 Oom.dotZ))
   have q225 := Oom.fuse_left _ _ _ _ _ _ q83 (Oom.V q38) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q226 := Oom.fuse_right _ _ _ _ _ _ q225 q190 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
   have q227 := Oom.fuse_cancel _ _ _ _ _ _ q226 (Oom.V c.s) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q232 := fun (q219 : Oom.Miss false q220 → False) (q221 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V c.s) q39)) → False) (q222 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999) q190 q39))) => have q230 := (fun (q224 : Oom.Holds false q220) => have q229 := (Oom.fuse_pos _ _ _ _ _ _ q228 rfl rfl rfl false _ q222 q224 :); (q221 q229 :) :);
     (Oom.pivot _ _ (fun (q223 : Oom.Miss false q220) => q219 q223) q230 :)
   let q234 := Oom.V (shield 1000000000000000000 * c.dT)
   have q236 := fun (q233 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.s) (Oom.dot (Int.negSucc 0) q234 Oom.dotZ)))) => Oom.Laws.V_le _ _ (s_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q234 _ _ _ rfl) q233)
   have q237 := Oom.fuse_right _ _ _ _ _ _ q74 q190 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
   have q238 := Oom.fuse_left _ _ _ _ _ _ q237 q234 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q239 := Oom.fuse_cancel _ _ _ _ _ _ q238 (Oom.V c.s) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q241 := Oom.fuse_right _ _ _ _ _ _ q79 q190 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q242 := Oom.fuse_left _ _ _ _ _ _ q241 (Oom.V c.dT) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
   have q243 := Oom.fuse_cancel _ _ _ _ _ _ q242 q234 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q244 := Oom.fuse_both _ _ _ _ _ _ q243 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q246 := Oom.V (shield 1000000000000000000 * c.dJ)
   have q248 := fun (q245 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dT) (Oom.dot (Int.negSucc 0) q246 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q246 _ _ _ rfl) q245)
   have q249 := Oom.fuse_right _ _ _ _ _ _ q74 q190 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q250 := Oom.fuse_left _ _ _ _ _ _ q249 q246 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q251 := Oom.fuse_cancel _ _ _ _ _ _ q250 (Oom.V c.dT) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q253 := Oom.fuse_right _ _ _ _ _ _ q79 q190 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q254 := Oom.fuse_left _ _ _ _ _ _ q253 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q255 := Oom.fuse_cancel _ _ _ _ _ _ q254 q246 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q256 := Oom.fuse_both _ _ _ _ _ _ q255 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q259 := fun (q257 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q257)
   have q260 := Oom.fuse_right _ _ _ _ _ _ q74 q190 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q261 := Oom.fuse_left _ _ _ _ _ _ q260 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q262 := Oom.fuse_cancel _ _ _ _ _ _ q261 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q264 := Oom.fuse_cancel _ _ _ _ _ _ q83 q190 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q267 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q190 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q268 := Oom.fuse_pos _ _ _ _ _ _ q266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q267
   have q269 := Oom.fuse_neg _ _ _ _ _ _ q263 rfl rfl rfl false false q268
   have q270 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q259 q269)
   have q271 := Oom.fuse_cancel _ _ _ _ _ _ q264 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q272 := Oom.fuse_both _ _ _ _ _ _ q271 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q273 := Oom.fuse_pos _ _ _ _ _ _ q272 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q270
   have q274 := Oom.fuse_neg _ _ _ _ _ _ q256 rfl rfl rfl false false q273
   have q275 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q246 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q274
   have q276 := Oom.fuse_cancel _ _ _ _ _ _ q83 q190 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
   have q277 := Oom.fuse_cancel _ _ _ _ _ _ q276 q246 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q278 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q279 := Oom.fuse_pos _ _ _ _ _ _ q278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q275)
   have q280 := Oom.fuse_neg _ _ _ _ _ _ q252 rfl rfl rfl false false q279
   have q281 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q248 q280)
   have q282 := Oom.fuse_cancel _ _ _ _ _ _ q276 (Oom.V c.dT) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q284 := Oom.fuse_pos _ _ _ _ _ _ q283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q281
   have q285 := Oom.fuse_neg _ _ _ _ _ _ q244 rfl rfl rfl false false q284
   have q286 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q234 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dT) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q285
   have q287 := Oom.fuse_cancel _ _ _ _ _ _ q83 q190 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
   have q288 := Oom.fuse_cancel _ _ _ _ _ _ q287 q234 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q290 := Oom.fuse_pos _ _ _ _ _ _ q289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q286)
   have q291 := Oom.fuse_neg _ _ _ _ _ _ q240 rfl rfl rfl false false q290
   let q293 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V f.d) (Oom.dot (Int.negSucc 0) (Oom.V c.s) Oom.dotZ))
   have q298 := Oom.fuse_right _ _ _ _ _ _ q225 (Oom.V c.s) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q299 := Oom.fuse_cancel _ _ _ _ _ _ q298 (Oom.V f.d) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q304 := fun (q292 : Oom.Miss false q293 → False) (q294 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V f.d) q39)) → False) (q295 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.V c.s) q39))) => have q302 := (fun (q297 : Oom.Holds false q293) => have q301 := (Oom.fuse_pos _ _ _ _ _ _ q300 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q295 q297 :); (q294 q301 :) :);
     (Oom.pivot _ _ (fun (q296 : Oom.Miss false q293) => q292 q296) q302 :)
   have q307 := fun (q305 : Oom.Miss false q293) => Oom.Laws.V_le _ _ (@Focus.d_low c f) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q305)
   have q308 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (@Focus.binary c f))
   have q309 := Oom.combine _ _ _ q232 (Oom.FM.Forward.lift1 _ _ q236 q291) (Oom.combine _ _ _ q304 q307 q308)
   have q310 := Oom.combine _ _ _ q205 (Oom.FM.Forward.lift1 _ _ q208 q218) q309
   have q311 := Oom.combine _ _ _ q175 (Oom.FM.Forward.lift1 _ _ q178 q188) q310
   have q312 := Oom.combine _ _ _ q122 (Oom.FM.Forward.lift1 _ _ q126 q158) q311
   have q313 := Oom.combine _ _ _ q69 (Oom.FM.Forward.lift1 _ _ q73 q105) q312
   have q319 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 333333333333333333333333333333333333333333333333333333) (Int.ofNat 333333333333333333333333333333333333333333333333333332999999999999999999999999999999999995)
   have q320 := Oom.fuse_cancel _ _ _ _ _ _ q319 q54 (Int.negSucc 333333333333333333333333333333333333333333333333333332) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q321 := @Eq.refl ℤ (Int.negSucc 333333333333333333333333333333333333333333333333333332999999999999999999999999999999999994)
   have q322 := Oom.fuse_both _ _ _ _ _ _ q320 Oom.dotU (Int.ofNat 5) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q321
   have q324 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000) (Int.ofNat 9999999999999999999999999999999999999999999999999999999999999999999999999997)
   have q325 := Oom.fuse_cancel _ _ _ _ _ _ q324 q54 (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q326 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999996)
   have q327 := Oom.fuse_both _ _ _ _ _ _ q325 Oom.dotU (Int.ofNat 3) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q326
   have q329 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000020000000000000000000000000000000000000000) (Int.ofNat 1)
   have q330 := Oom.fuse_left _ _ _ _ _ _ q329 (Oom.V q38) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q331 := Oom.fuse_cancel _ _ _ _ _ _ q330 q54 (Int.negSucc 105000000000000019999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q332 := @Eq.refl ℤ (Int.negSucc 105000000000000019999999999999999999999999999999999999999999999999999999999999999999999999996)
   have q333 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.ofNat 3) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 105000000000000019999999999999999999999999999999999999999999999999999999999999999999999999996) q332
   have q336 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000019999999999999999999999999999999999980000) (Int.ofNat 1)
   have q337 := Oom.fuse_left _ _ _ _ _ _ q336 (Oom.V q38) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q338 := Oom.fuse_cancel _ _ _ _ _ _ q337 q54 (Int.negSucc 105000000000000019999999999999999999999999999999999979999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q339 := @Eq.refl ℤ (Int.negSucc 105000000000000019999999999999999999999999999999999979999999999999999999999999999999999999990)
   have q340 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.ofNat 9) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 105000000000000019999999999999999999999999999999999979999999999999999999999999999999999999990) q339
   have q343 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000019999999999999999999999999999999999980000) (Int.ofNat 1)
   have q344 := Oom.fuse_left _ _ _ _ _ _ q343 (Oom.V q38) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q345 := Oom.fuse_cancel _ _ _ _ _ _ q344 q54 (Int.negSucc 104000000000000019999999999999999999999999999999999979999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q346 := @Eq.refl ℤ (Int.negSucc 104000000000000019999999999999999999999999999999999979999999999999999999999999999999999999989)
   have q347 := Oom.fuse_both _ _ _ _ _ _ q345 Oom.dotU (Int.ofNat 10) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000019999999999999999999999999999999999979999999999999999999999999999999999999989) q346
   have q349 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000019999999999999999999999999999999999979999) (Int.ofNat 1)
   have q350 := Oom.fuse_left _ _ _ _ _ _ q349 (Oom.V q38) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q351 := Oom.fuse_cancel _ _ _ _ _ _ q350 q54 (Int.negSucc 105000000000000019999999999999999999999999999999999979998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q352 := @Eq.refl ℤ (Int.negSucc 105000000000000019999999999999999999999999999999999979998999999999999999999999999999999999974)
   have q353 := Oom.fuse_both _ _ _ _ _ _ q351 Oom.dotU (Int.ofNat 25) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 105000000000000019999999999999999999999999999999999979998999999999999999999999999999999999974) q352
   have q356 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 246913580246913580246913580246913580000) (Int.ofNat 246913580246913580246913580246913579999999999999999999999999999999999987653)
   have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 q54 (Int.negSucc 246913580246913580246913580246913579999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q358 := @Eq.refl ℤ (Int.negSucc 246913580246913580246913580246913579999999999999999999999999999999999987652)
   have q359 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.ofNat 12347) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q358
   have q361 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000019999999999999999999999999999999999980000) (Int.ofNat 104000000000000019999999999999999999999999999999999979999999999999999999999999999999998999893)
   have q362 := Oom.fuse_cancel _ _ _ _ _ _ q361 q54 (Int.negSucc 104000000000000019999999999999999999999999999999999979999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q363 := @Eq.refl ℤ (Int.negSucc 104000000000000019999999999999999999999999999999999979999999999999999999999999999999998999892)
   have q364 := Oom.fuse_both _ _ _ _ _ _ q362 Oom.dotU (Int.ofNat 1000107) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q363
   have q366 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 625000000000000119047619047619047619047619047619047500) (Int.ofNat 625000000000000119047619047619047619047619047619047499999999999999999999999999999999994047)
   have q367 := Oom.fuse_cancel _ _ _ _ _ _ q366 q54 (Int.negSucc 625000000000000119047619047619047619047619047619047499) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q368 := @Eq.refl ℤ (Int.negSucc 625000000000000119047619047619047619047619047619047499999999999999999999999999999999994046)
   have q369 := Oom.fuse_both _ _ _ _ _ _ q367 Oom.dotU (Int.ofNat 5953) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q368
   have q371 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 6500000000000001249999999999999999999999999999999998750) (Int.ofNat 6500000000000001249999999999999999999999999999999998749999999999999999999999999999999999999)
   have q372 := Oom.fuse_cancel _ _ _ _ _ _ q371 q54 (Int.negSucc 6500000000000001249999999999999999999999999999999998749) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q373 := @Eq.refl ℤ (Int.negSucc 6500000000000001249999999999999999999999999999999998749999999999999999999999999999999999998)
   have q374 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q373
   have q376 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000019999999999999999999999999999999999979999) (Int.ofNat 105000000000000019999999999999999999999999999999999979998999999999999999999999999999998999880)
   have q377 := Oom.fuse_cancel _ _ _ _ _ _ q376 q54 (Int.negSucc 105000000000000019999999999999999999999999999999999979998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q378 := @Eq.refl ℤ (Int.negSucc 105000000000000019999999999999999999999999999999999979998999999999999999999999999999998999879)
   have q379 := Oom.fuse_both _ _ _ _ _ _ q377 Oom.dotU (Int.ofNat 1000120) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q378
   have q384 := fun (q314 : Oom.Miss false q56 → False) (q315 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 333333333333333333333333333333333333333333333333333332) q54 Oom.dotZ)) → Oom.Miss true (Oom.dot
     (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999) q54 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000019999999999999999999999999999999999999999) q54 q42)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000019999999999999999999999999999999999979999) q54 q42)) → Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot
     (Int.negSucc 104000000000000019999999999999999999999999999999999979999) q54 q42)) → Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000019999999999999999999999999999999999979998) q54 q42)) → Oom.Miss true (Oom.dot (Int.ofNat 12347) Oom.dotU (Oom.dot (Int.negSucc 246913580246913580246913580246913579999) q54 Oom.dotZ)) → Oom.Miss true
     (Oom.dot (Int.ofNat 1000107) Oom.dotU (Oom.dot (Int.negSucc 104000000000000019999999999999999999999999999999999979999) q54 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 5953) Oom.dotU (Oom.dot
     (Int.negSucc 625000000000000119047619047619047619047619047619047499) q54 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 6500000000000001249999999999999999999999999999999998749) q54 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 1000120) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000019999999999999999999999999999999999979998) q54 Oom.dotZ)) → False) (q316 : Oom.Miss true (Oom.dot
     (Int.negSucc 104000000000000019999999999999999999999999999999999979999999999999999999999999999999999999989) Oom.dotU q42)) => have q334 := (Oom.weaken true true
     (Int.negSucc 105000000000000019999999999999999999999999999999999999999999999999999999999999999999999999996) (Int.negSucc 104000000000000019999999999999999999999999999999999979999999999999999999999999999999999999989) q42 rfl q316 :);
     have q341 := (Oom.weaken true true (Int.negSucc 105000000000000019999999999999999999999999999999999979999999999999999999999999999999999999990)
     (Int.negSucc 104000000000000019999999999999999999999999999999999979999999999999999999999999999999999999989) q42 rfl q316 :); have q354 := (Oom.weaken true true
     (Int.negSucc 105000000000000019999999999999999999999999999999999979998999999999999999999999999999999999974) (Int.negSucc 104000000000000019999999999999999999999999999999999979999999999999999999999999999999999999989) q42 rfl q316 :);
     have q382 := (fun (q318 : Oom.Holds false q56) => have q323 := (Oom.fuse_pos _ _ _ _ _ _ q322 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318 :);
     have q328 := (Oom.fuse_pos _ _ _ _ _ _ q327 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318 :); have q335 := (Oom.fuse_pos _ _ _ _ _ _ q333 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q334 q318 :); have q342 := (Oom.fuse_pos _ _ _ _ _ _ q340 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q341 q318 :);
     have q348 := (Oom.fuse_pos _ _ _ _ _ _ q347 rfl rfl rfl true _ q316 q318 :); have q355 := (Oom.fuse_pos _ _ _ _ _ _ q353 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q354 q318 :);
     have q360 := (Oom.fuse_pos _ _ _ _ _ _ q359 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318 :); have q365 := (Oom.fuse_pos _ _ _ _ _ _ q364 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318 :); have q370 := (Oom.fuse_pos _ _ _ _ _ _ q369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q318 :); have q375 := (Oom.fuse_pos _ _ _ _ _ _ q374 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318 :);
     have q380 := (Oom.fuse_pos _ _ _ _ _ _ q379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318 :); (q315 q323 q328 q335 q342 q348 q355 q360 q365 q370 q375 q380 :) :);
     (Oom.pivot _ _ (fun (q317 : Oom.Miss false q56) => q314 q317) q382 :)
   let q387 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 9999) q107 Oom.dotZ)
   let q388 := Oom.dot (Int.ofNat 20000) q54 q42
   let q389 := Oom.dot (Int.ofNat 20001) q54 q42
   let q390 := Oom.dot (Int.ofNat 20000) q54 Oom.dotZ
   let q391 := Oom.dot (Int.negSucc 19999) q107 q390
   let q392 := Oom.dot (Int.ofNat 1000107) Oom.dotU q391
   have q406 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 3)
   have q407 := Oom.fuse_both _ _ _ _ _ _ q406 q54 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 333333333333333333333333333333333333333333333333333332) rfl
   have q408 := Oom.fuse_cancel _ _ _ _ _ _ q407 q107 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q409 := Oom.fuse_both _ _ _ _ _ _ q408 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 15))
   have q411 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
   have q412 := Oom.fuse_right _ _ _ _ _ _ q411 q54 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999) rfl
   have q413 := Oom.fuse_cancel _ _ _ _ _ _ q412 q107 (Int.negSucc 9999) (Int.ofNat 1) rfl
   have q414 := Oom.fuse_both _ _ _ _ _ _ q413 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q416 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000020000) (Int.ofNat 1)
   have q417 := Oom.fuse_left _ _ _ _ _ _ q416 (Oom.V q38) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q418 := Oom.fuse_right _ _ _ _ _ _ q417 q54 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 105000000000000019999999999999999999999999999999999999999) rfl
   have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 q107 (Int.negSucc 105000000000000019999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
   have q422 := Oom.fuse_both _ _ _ _ _ _ q417 q54 (Int.ofNat 20000) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 105000000000000019999999999999999999999999999999999979999) rfl
   have q423 := Oom.fuse_cancel _ _ _ _ _ _ q422 q107 (Int.negSucc 105000000000000019999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q424 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q426 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000020000) (Int.ofNat 1)
   have q427 := Oom.fuse_left _ _ _ _ _ _ q426 (Oom.V q38) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q428 := Oom.fuse_both _ _ _ _ _ _ q427 q54 (Int.ofNat 20000) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000019999999999999999999999999999999999979999) rfl
   have q429 := Oom.fuse_cancel _ _ _ _ _ _ q428 q107 (Int.negSucc 104000000000000019999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q430 := Oom.fuse_both _ _ _ _ _ _ q429 Oom.dotU (Int.ofNat 10) (Int.ofNat 0) (Int.ofNat 10) rfl
   have q432 := Oom.fuse_both _ _ _ _ _ _ q417 q54 (Int.ofNat 20001) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 105000000000000019999999999999999999999999999999999979998) rfl
   have q433 := Oom.fuse_cancel _ _ _ _ _ _ q432 q107 (Int.negSucc 105000000000000019999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q434 := Oom.fuse_both _ _ _ _ _ _ q433 Oom.dotU (Int.ofNat 25) (Int.ofNat 0) (Int.ofNat 25) (@Eq.refl ℤ (Int.ofNat 25))
   have q436 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000) (Int.ofNat 81)
   have q437 := Oom.fuse_both _ _ _ _ _ _ q436 q54 (Int.ofNat 20000) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 246913580246913580246913580246913579999) rfl
   have q438 := Oom.fuse_cancel _ _ _ _ _ _ q437 q107 (Int.negSucc 19999) (Int.ofNat 1) rfl
   have q439 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.ofNat 1000107) (Int.ofNat 0) (Int.ofNat 12347) (@Eq.refl ℤ (Int.ofNat 1000107))
   have q441 := Oom.fuse_both _ _ _ _ _ _ q426 q54 (Int.ofNat 20000) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000019999999999999999999999999999999999979999) rfl
   have q442 := Oom.fuse_cancel _ _ _ _ _ _ q441 q107 (Int.negSucc 104000000000000019999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q443 := Oom.fuse_both _ _ _ _ _ _ q442 Oom.dotU (Int.ofNat 1000107) (Int.ofNat 0) (Int.ofNat 1000107) (@Eq.refl ℤ (Int.ofNat 1000107))
   have q445 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 13125000000000002500) (Int.ofNat 21)
   have q446 := Oom.fuse_both _ _ _ _ _ _ q445 q54 (Int.ofNat 2500) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 625000000000000119047619047619047619047619047619047499) rfl
   have q447 := Oom.fuse_cancel _ _ _ _ _ _ q446 q107 (Int.negSucc 13125000000000002499) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q448 := Oom.fuse_both _ _ _ _ _ _ q447 Oom.dotU (Int.ofNat 125013) (Int.ofNat 0) (Int.ofNat 5953) (@Eq.refl ℤ (Int.ofNat 125013))
   have q450 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 6500000000000001250) (Int.ofNat 1)
   have q451 := Oom.fuse_both _ _ _ _ _ _ q450 q54 (Int.ofNat 1250) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 6500000000000001249999999999999999999999999999999998749) rfl
   have q452 := Oom.fuse_cancel _ _ _ _ _ _ q451 q107 (Int.negSucc 6500000000000001249) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q455 := Oom.fuse_both _ _ _ _ _ _ q416 q54 (Int.ofNat 20001) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 105000000000000019999999999999999999999999999999999979998) rfl
   have q456 := Oom.fuse_cancel _ _ _ _ _ _ q455 q107 (Int.negSucc 105000000000000019999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q457 := Oom.fuse_both _ _ _ _ _ _ q456 Oom.dotU (Int.ofNat 1000120) (Int.ofNat 0) (Int.ofNat 1000120) (@Eq.refl ℤ (Int.ofNat 1000120))
   have q462 := fun (q385 : Oom.Miss false q108 → False) (q386 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999) q107 q55)) → Oom.Miss true q387 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU
     (Oom.dot (Int.negSucc 105000000000000019999) q107 q42)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 105000000000000019999) q107 q388)) → Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot
     (Int.negSucc 104000000000000019999) q107 q388)) → Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot (Int.negSucc 105000000000000019999) q107 q389)) → Oom.Miss true q392 → Oom.Miss true (Oom.dot (Int.ofNat 1000107) Oom.dotU
     (Oom.dot (Int.negSucc 104000000000000019999) q107 q390)) → Oom.Miss true (Oom.dot (Int.ofNat 125013) Oom.dotU (Oom.dot (Int.negSucc 13125000000000002499) q107 (Oom.dot (Int.ofNat 2500) q54 Oom.dotZ))) → Oom.Miss true (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 6500000000000001249) q107 (Oom.dot (Int.ofNat 1250) q54 Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 1000120) Oom.dotU (Oom.dot (Int.negSucc 105000000000000019999) q107 (Oom.dot
     (Int.ofNat 20001) q54 Oom.dotZ))) → False) (q393 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 333333333333333333333333333333333333333333333333333332) q54 Oom.dotZ))) (q394 : Oom.Miss true (Oom.dot
     (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 9999999999999999999999999999999999999999) q54 Oom.dotZ))) (q395 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000019999999999999999999999999999999999999999) q54 q42))) (q396 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 105000000000000019999999999999999999999999999999999979999) q54 q42)))
     (q397 : Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 104000000000000019999999999999999999999999999999999979999) q54 q42))) (q398 : Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000019999999999999999999999999999999999979998) q54 q42))) (q399 : Oom.Miss true (Oom.dot (Int.ofNat 12347) Oom.dotU (Oom.dot (Int.negSucc 246913580246913580246913580246913579999) q54 Oom.dotZ)))
     (q400 : Oom.Miss true (Oom.dot (Int.ofNat 1000107) Oom.dotU (Oom.dot (Int.negSucc 104000000000000019999999999999999999999999999999999979999) q54 Oom.dotZ))) (q401 : Oom.Miss true (Oom.dot (Int.ofNat 5953) Oom.dotU (Oom.dot
     (Int.negSucc 625000000000000119047619047619047619047619047619047499) q54 Oom.dotZ))) (q402 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 6500000000000001249999999999999999999999999999999998749) q54 Oom.dotZ)))
     (q403 : Oom.Miss true (Oom.dot (Int.ofNat 1000120) Oom.dotU (Oom.dot (Int.negSucc 105000000000000019999999999999999999999999999999999979998) q54 Oom.dotZ))) => have q460 := (fun (q405 : Oom.Holds false q108) =>
     have q410 := (Oom.fuse_pos _ _ _ _ _ _ q409 rfl rfl rfl true _ q393 q405 :); have q415 := (Oom.fuse_pos _ _ _ _ _ _ q414 rfl rfl rfl true _ q394 q405 :); have q421 := (Oom.fuse_pos _ _ _ _ _ _ q420 rfl rfl rfl true _ q395 q405 :);
     have q425 := (Oom.fuse_pos _ _ _ _ _ _ q424 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q396 q405 :); have q431 := (Oom.fuse_pos _ _ _ _ _ _ q430 rfl rfl rfl true _ q397 q405 :);
     have q435 := (Oom.fuse_pos _ _ _ _ _ _ q434 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q398 q405 :); have q440 := (Oom.fuse_pos _ _ _ _ _ _ q439 rfl rfl rfl true _ q399 q405 :);
     have q444 := (Oom.fuse_pos _ _ _ _ _ _ q443 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q400 q405 :); have q449 := (Oom.fuse_pos _ _ _ _ _ _ q448 rfl rfl rfl true _ q401 q405 :);
     have q454 := (Oom.fuse_pos _ _ _ _ _ _ q453 rfl rfl rfl true _ q402 q405 :); have q458 := (Oom.fuse_pos _ _ _ _ _ _ q457 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q403 q405 :);
     (q386 q410 q415 q421 q425 q431 q435 q440 q444 q449 q454 q458 :) :); (Oom.pivot _ _ (fun (q404 : Oom.Miss false q108) => q385 q404) q460 :)
   let q465 := Oom.dot (Int.negSucc 19999) q107 q42
   let q466 := Oom.dot (Int.negSucc 19999) q107 q388
   let q467 := Oom.dot (Int.negSucc 103) q160 q466
   let q468 := Oom.dot (Int.ofNat 10) Oom.dotU q467
   let q469 := Oom.dot (Int.negSucc 19999) q107 q389
   let q470 := Oom.dot (Int.negSucc 103) q160 q391
   let q471 := Oom.dot (Int.ofNat 1000107) Oom.dotU q470
   let q472 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 12) q160 (Oom.dot (Int.negSucc 2499) q107 (Oom.dot (Int.ofNat 2500) q54 Oom.dotZ)))
   let q473 := Oom.dot (Int.negSucc 19999) q107 (Oom.dot (Int.ofNat 20001) q54 Oom.dotZ)
   have q487 := Oom.fuse_left _ _ _ _ _ _ q83 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q488 := Oom.fuse_right _ _ _ _ _ _ q487 q107 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
   have q489 := Oom.fuse_cancel _ _ _ _ _ _ q488 q160 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q490 := Oom.fuse_both _ _ _ _ _ _ q489 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q492 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105) (Int.ofNat 1)
   have q493 := Oom.fuse_left _ _ _ _ _ _ q492 (Oom.V q38) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q494 := Oom.fuse_both _ _ _ _ _ _ q493 q107 (Int.negSucc 19999) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000019999) rfl
   have q495 := Oom.fuse_cancel _ _ _ _ _ _ q494 q160 (Int.negSucc 104) (Int.ofNat 1) rfl
   have q496 := Oom.fuse_both _ _ _ _ _ _ q495 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
   have q498 := Oom.fuse_left _ _ _ _ _ _ q493 q54 (Int.ofNat 20000) (Int.ofNat 20000) rfl
   have q499 := Oom.fuse_both _ _ _ _ _ _ q498 q107 (Int.negSucc 19999) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000019999) rfl
   have q500 := Oom.fuse_cancel _ _ _ _ _ _ q499 q160 (Int.negSucc 104) (Int.ofNat 1) rfl
   have q501 := Oom.fuse_both _ _ _ _ _ _ q500 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q503 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104) (Int.ofNat 1)
   have q504 := Oom.fuse_left _ _ _ _ _ _ q503 (Oom.V q38) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q505 := Oom.fuse_left _ _ _ _ _ _ q504 q54 (Int.ofNat 20000) (Int.ofNat 20000) rfl
   have q506 := Oom.fuse_both _ _ _ _ _ _ q505 q107 (Int.negSucc 19999) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000019999) rfl
   have q507 := Oom.fuse_cancel _ _ _ _ _ _ q506 q160 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q508 := Oom.fuse_both _ _ _ _ _ _ q507 Oom.dotU (Int.ofNat 10) (Int.ofNat 0) (Int.ofNat 10) rfl
   have q510 := Oom.fuse_left _ _ _ _ _ _ q493 q54 (Int.ofNat 20001) (Int.ofNat 20001) rfl
   have q511 := Oom.fuse_both _ _ _ _ _ _ q510 q107 (Int.negSucc 19999) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000019999) rfl
   have q512 := Oom.fuse_cancel _ _ _ _ _ _ q511 q160 (Int.negSucc 104) (Int.ofNat 1) rfl
   have q513 := Oom.fuse_both _ _ _ _ _ _ q512 Oom.dotU (Int.ofNat 25) (Int.ofNat 0) (Int.ofNat 25) (@Eq.refl ℤ (Int.ofNat 25))
   have q515 := Oom.fuse_left _ _ _ _ _ _ q503 q54 (Int.ofNat 20000) (Int.ofNat 20000) rfl
   have q516 := Oom.fuse_both _ _ _ _ _ _ q515 q107 (Int.negSucc 19999) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000019999) rfl
   have q517 := Oom.fuse_cancel _ _ _ _ _ _ q516 q160 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q518 := Oom.fuse_both _ _ _ _ _ _ q517 Oom.dotU (Int.ofNat 1000107) (Int.ofNat 0) (Int.ofNat 1000107) (@Eq.refl ℤ (Int.ofNat 1000107))
   have q520 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105) (Int.ofNat 8)
   have q521 := Oom.fuse_left _ _ _ _ _ _ q520 q54 (Int.ofNat 20000) (Int.ofNat 2500) rfl
   have q522 := Oom.fuse_both _ _ _ _ _ _ q521 q107 (Int.negSucc 19999) (Int.negSucc 999999999999999999) (Int.negSucc 13125000000000002499) rfl
   have q523 := Oom.fuse_cancel _ _ _ _ _ _ q522 q160 (Int.negSucc 104) (Int.ofNat 1) rfl
   have q524 := Oom.fuse_both _ _ _ _ _ _ q523 Oom.dotU (Int.ofNat 1000104) (Int.ofNat 0) (Int.ofNat 125013) rfl
   have q526 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 13) (Int.ofNat 2)
   have q527 := Oom.fuse_left _ _ _ _ _ _ q526 q54 (Int.ofNat 2500) (Int.ofNat 1250) rfl
   have q528 := Oom.fuse_both _ _ _ _ _ _ q527 q107 (Int.negSucc 2499) (Int.negSucc 999999999999999999) (Int.negSucc 6500000000000001249) rfl
   have q529 := Oom.fuse_cancel _ _ _ _ _ _ q528 q160 (Int.negSucc 12) (Int.ofNat 1) rfl
   have q530 := Oom.fuse_both _ _ _ _ _ _ q529 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q532 := Oom.fuse_left _ _ _ _ _ _ q492 q54 (Int.ofNat 20001) (Int.ofNat 20001) rfl
   have q533 := Oom.fuse_both _ _ _ _ _ _ q532 q107 (Int.negSucc 19999) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000019999) rfl
   have q534 := Oom.fuse_cancel _ _ _ _ _ _ q533 q160 (Int.negSucc 104) (Int.ofNat 1) rfl
   have q535 := Oom.fuse_both _ _ _ _ _ _ q534 Oom.dotU (Int.ofNat 1000120) (Int.ofNat 0) (Int.ofNat 1000120) (@Eq.refl ℤ (Int.ofNat 1000120))
   have q540 := fun (q463 : Oom.Miss false q161 → False) (q464 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q160 q55)) → Oom.Miss true q387 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 104) q160 q465)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 104) q160 q466)) → Oom.Miss true q468 → Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot
     (Int.negSucc 104) q160 q469)) → Oom.Miss true q392 → Oom.Miss true q471 → Oom.Miss true (Oom.dot (Int.ofNat 1000104) Oom.dotU (Oom.dot (Int.negSucc 104) q160 q391)) → Oom.Miss true q472 → Oom.Miss true (Oom.dot
     (Int.ofNat 1000120) Oom.dotU (Oom.dot (Int.negSucc 104) q160 q473)) → False) (q474 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999) q107 q55))) (q475 : Oom.Miss true q387) (q476 : Oom.Miss true
     (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 105000000000000019999) q107 q42))) (q477 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 105000000000000019999) q107 q388))) (q478 : Oom.Miss true (Oom.dot
     (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 104000000000000019999) q107 q388))) (q479 : Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot (Int.negSucc 105000000000000019999) q107 q389))) (q480 : Oom.Miss true q392)
     (q481 : Oom.Miss true (Oom.dot (Int.ofNat 1000107) Oom.dotU (Oom.dot (Int.negSucc 104000000000000019999) q107 q390))) (q482 : Oom.Miss true (Oom.dot (Int.ofNat 125013) Oom.dotU (Oom.dot (Int.negSucc 13125000000000002499) q107 (Oom.dot
     (Int.ofNat 2500) q54 Oom.dotZ)))) (q483 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 6500000000000001249) q107 (Oom.dot (Int.ofNat 1250) q54 Oom.dotZ)))) (q484 : Oom.Miss true (Oom.dot
     (Int.ofNat 1000120) Oom.dotU (Oom.dot (Int.negSucc 105000000000000019999) q107 (Oom.dot (Int.ofNat 20001) q54 Oom.dotZ)))) => have q538 := (fun (q486 : Oom.Holds false q161) =>
     have q491 := (Oom.fuse_pos _ _ _ _ _ _ q490 rfl rfl rfl true _ q474 q486 :); have q497 := (Oom.fuse_pos _ _ _ _ _ _ q496 rfl rfl rfl true _ q476 q486 :); have q502 := (Oom.fuse_pos _ _ _ _ _ _ q501 rfl rfl rfl true _ q477 q486 :);
     have q509 := (Oom.fuse_pos _ _ _ _ _ _ q508 rfl rfl rfl true _ q478 q486 :); have q514 := (Oom.fuse_pos _ _ _ _ _ _ q513 rfl rfl rfl true _ q479 q486 :); have q519 := (Oom.fuse_pos _ _ _ _ _ _ q518 rfl rfl rfl true _ q481 q486 :);
     have q525 := (Oom.fuse_pos _ _ _ _ _ _ q524 rfl rfl rfl true _ q482 q486 :); have q531 := (Oom.fuse_pos _ _ _ _ _ _ q530 rfl rfl rfl true _ q483 q486 :); have q536 := (Oom.fuse_pos _ _ _ _ _ _ q535 rfl rfl rfl true _ q484 q486 :);
     (q464 q491 q475 q497 q502 q509 q514 q480 q519 q525 q531 q536 :) :); (Oom.pivot _ _ (fun (q485 : Oom.Miss false q161) => q463 q485) q538 :)
   let q542 := Oom.V f.bits
   let q543 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q542 (Oom.dot (Int.negSucc 0) q160 Oom.dotZ))
   let q545 := Oom.dot (Int.negSucc 103) q160 q465
   let q546 := Oom.dot (Int.negSucc 0) q542 q545
   let q547 := Oom.dot (Int.ofNat 3) Oom.dotU q546
   let q548 := Oom.dot (Int.negSucc 0) q542 q467
   let q549 := Oom.dot (Int.ofNat 9) Oom.dotU q548
   let q550 := Oom.dot (Int.negSucc 0) q542 q470
   let q551 := Oom.dot (Int.ofNat 1000104) Oom.dotU q550
   have q565 := Oom.fuse_right _ _ _ _ _ _ q487 q160 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q566 := Oom.fuse_cancel _ _ _ _ _ _ q565 q542 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q567 := Oom.fuse_both _ _ _ _ _ _ q566 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q569 := Oom.fuse_left _ _ _ _ _ _ q83 (Oom.V q38) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q570 := Oom.fuse_left _ _ _ _ _ _ q569 q107 (Int.negSucc 19999) (Int.negSucc 19999) rfl
   have q571 := Oom.fuse_both _ _ _ _ _ _ q570 q160 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q572 := Oom.fuse_cancel _ _ _ _ _ _ q571 q542 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q573 := Oom.fuse_both _ _ _ _ _ _ q572 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
   have q575 := Oom.fuse_left _ _ _ _ _ _ q569 q54 (Int.ofNat 20000) (Int.ofNat 20000) rfl
   have q576 := Oom.fuse_left _ _ _ _ _ _ q575 q107 (Int.negSucc 19999) (Int.negSucc 19999) rfl
   have q577 := Oom.fuse_both _ _ _ _ _ _ q576 q160 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q578 := Oom.fuse_cancel _ _ _ _ _ _ q577 q542 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q579 := Oom.fuse_both _ _ _ _ _ _ q578 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) rfl
   have q581 := Oom.fuse_left _ _ _ _ _ _ q569 q54 (Int.ofNat 20001) (Int.ofNat 20001) rfl
   have q582 := Oom.fuse_left _ _ _ _ _ _ q581 q107 (Int.negSucc 19999) (Int.negSucc 19999) rfl
   have q583 := Oom.fuse_both _ _ _ _ _ _ q582 q160 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q584 := Oom.fuse_cancel _ _ _ _ _ _ q583 q542 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q585 := Oom.fuse_both _ _ _ _ _ _ q584 Oom.dotU (Int.ofNat 25) (Int.ofNat 0) (Int.ofNat 25) rfl
   have q587 := Oom.fuse_left _ _ _ _ _ _ q83 q54 (Int.ofNat 20000) (Int.ofNat 20000) rfl
   have q588 := Oom.fuse_left _ _ _ _ _ _ q587 q107 (Int.negSucc 19999) (Int.negSucc 19999) rfl
   have q589 := Oom.fuse_both _ _ _ _ _ _ q588 q160 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q590 := Oom.fuse_cancel _ _ _ _ _ _ q589 q542 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q591 := Oom.fuse_both _ _ _ _ _ _ q590 Oom.dotU (Int.ofNat 1000104) (Int.ofNat 0) (Int.ofNat 1000104) rfl
   have q593 := Oom.fuse_left _ _ _ _ _ _ q83 q54 (Int.ofNat 20001) (Int.ofNat 20001) rfl
   have q594 := Oom.fuse_left _ _ _ _ _ _ q593 q107 (Int.negSucc 19999) (Int.negSucc 19999) rfl
   have q595 := Oom.fuse_both _ _ _ _ _ _ q594 q160 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q596 := Oom.fuse_cancel _ _ _ _ _ _ q595 q542 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q597 := Oom.fuse_both _ _ _ _ _ _ q596 Oom.dotU (Int.ofNat 1000120) (Int.ofNat 0) (Int.ofNat 1000120) rfl
   have q602 := fun (q541 : Oom.Miss false q543 → False) (q544 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot
     (Int.negSucc 0) q542 q55)) → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q549 → Oom.Miss true q468 → Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot (Int.negSucc 0) q542 (Oom.dot
     (Int.negSucc 103) q160 q469))) → Oom.Miss true q392 → Oom.Miss true q471 → Oom.Miss true q551 → Oom.Miss true q472 → Oom.Miss true (Oom.dot (Int.ofNat 1000120) Oom.dotU (Oom.dot (Int.negSucc 0) q542 (Oom.dot
     (Int.negSucc 103) q160 q473))) → False) (q552 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q160 q55))) (q553 : Oom.Miss true q387) (q554 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 104) q160 q465))) (q555 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 104) q160 q466))) (q556 : Oom.Miss true q468) (q557 : Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot
     (Int.negSucc 104) q160 q469))) (q558 : Oom.Miss true q392) (q559 : Oom.Miss true q471) (q560 : Oom.Miss true (Oom.dot (Int.ofNat 1000104) Oom.dotU (Oom.dot (Int.negSucc 104) q160 q391))) (q561 : Oom.Miss true q472)
     (q562 : Oom.Miss true (Oom.dot (Int.ofNat 1000120) Oom.dotU (Oom.dot (Int.negSucc 104) q160 q473))) => have q600 := (fun (q564 : Oom.Holds false q543) => have q568 := (Oom.fuse_pos _ _ _ _ _ _ q567 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q552 q564 :); have q574 := (Oom.fuse_pos _ _ _ _ _ _ q573 rfl rfl rfl true _ q554 q564 :); have q580 := (Oom.fuse_pos _ _ _ _ _ _ q579 rfl rfl rfl true _ q555 q564 :);
     have q586 := (Oom.fuse_pos _ _ _ _ _ _ q585 rfl rfl rfl true _ q557 q564 :); have q592 := (Oom.fuse_pos _ _ _ _ _ _ q591 rfl rfl rfl true _ q560 q564 :); have q598 := (Oom.fuse_pos _ _ _ _ _ _ q597 rfl rfl rfl true _ q562 q564 :);
     (q544 q568 q553 q574 q580 q556 q586 q558 q559 q592 q561 q598 :) :); (Oom.pivot _ _ (fun (q563 : Oom.Miss false q543) => q541 q563) q600 :)
   let q604 := Oom.L c.s
   let q605 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q604 (Oom.dot (Int.negSucc 0) q160 Oom.dotZ))
   let q607 := Oom.dot (Int.ofNat 1) q542 Oom.dotZ
   have q611 := Oom.fuse_right _ _ _ _ _ _ q83 q160 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q612 := Oom.fuse_left _ _ _ _ _ _ q611 q542 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q613 := Oom.fuse_cancel _ _ _ _ _ _ q612 q604 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q614 := Oom.fuse_both _ _ _ _ _ _ q613 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q618 := fun (q603 : Oom.Miss false q605 → False) (q606 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q604 q607)) → False) (q608 : Oom.Miss false q543) => have q616 := (fun (q610 : Oom.Holds false q605) =>
     have q615 := (Oom.fuse_pos _ _ _ _ _ _ q614 rfl rfl rfl false _ q608 q610 :); (q606 q615 :) :); (Oom.pivot _ _ (fun (q609 : Oom.Miss false q605) => q603 q609) q616 :)
   let q620 := Oom.L (2 ^ c.S)
   have q622 := fun (q619 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q604 (Oom.dot (Int.negSucc 0) q620 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q620 q604 _ _ rfl) q619)
   have q623 := Oom.fuse_right _ _ _ _ _ _ q74 q160 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q624 := Oom.fuse_left _ _ _ _ _ _ q623 q620 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q625 := Oom.fuse_cancel _ _ _ _ _ _ q624 q604 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q626 := Oom.fuse_both _ _ _ _ _ _ q625 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q627 := Oom.fuse_cancel _ _ _ _ _ _ q83 q160 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q628 := Oom.fuse_cancel _ _ _ _ _ _ q627 q620 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q629 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q630 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
   have q631 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q620 (Oom.dot (Int.negSucc 0) q160 Oom.dotZ))) q630
   have q632 := Oom.fuse_pos _ _ _ _ _ _ q629 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q631
   have q633 := Oom.fuse_neg _ _ _ _ _ _ q626 rfl rfl rfl false false q632
   let q635 := Oom.L f.d
   let q636 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q635 (Oom.dot (Int.negSucc 0) q604 Oom.dotZ))
   have q641 := Oom.fuse_left _ _ _ _ _ _ q83 q542 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q642 := Oom.fuse_right _ _ _ _ _ _ q641 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q643 := Oom.fuse_cancel _ _ _ _ _ _ q642 q635 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q644 := Oom.fuse_both _ _ _ _ _ _ q643 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q648 := fun (q634 : Oom.Miss false q636 → False) (q637 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q635 q607)) → False) (q638 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q604 q607))) => have q646 := (fun (q640 : Oom.Holds false q636) => have q645 := (Oom.fuse_pos _ _ _ _ _ _ q644 rfl rfl rfl false _ q638 q640 :); (q637 q645 :) :);
     (Oom.pivot _ _ (fun (q639 : Oom.Miss false q636) => q634 q639) q646 :)
   have q651 := fun (q649 : Oom.Miss false q636) => Oom.Laws.L_leRow _ _ (@Focus.d_low c f) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q604 q635 _ _ rfl) q649)
   have q652 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.binary c f))
   have q653 := Oom.fuse_right _ _ _ _ _ _ q74 q542 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q654 := Oom.fuse_left _ _ _ _ _ _ q653 (Oom.L q38) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q655 := Oom.fuse_cancel _ _ _ _ _ _ q654 q635 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q656 := Oom.fuse_both _ _ _ _ _ _ q655 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q657 := Oom.fuse_cancel _ _ _ _ _ _ q83 q542 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q658 := Oom.fuse_cancel _ _ _ _ _ _ q657 (Oom.L q38) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q659 := Oom.fuse_both _ _ _ _ _ _ q658 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q660 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q38) q607)) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q38))
   have q661 := Oom.fuse_pos _ _ _ _ _ _ q659 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q660
   have q662 := Oom.fuse_neg _ _ _ _ _ _ q656 rfl rfl rfl false false q661
   have q663 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q635 (Oom.dot (Int.ofNat 1) (Oom.L q38) Oom.dotZ)))) _ q652 q662
   have q664 := Oom.combine _ _ _ q618 (Oom.FM.Forward.lift1 _ _ q622 q633) (Oom.combine _ _ _ q648 q651 q663)
   let q666 := Oom.L c.R0
   let q667 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q666 q55)
   let q669 := Oom.dot (Int.negSucc 0) q542 Oom.dotZ
   let q670 := Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.ofNat 1) q666 q669)
   let q671 := Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot (Int.ofNat 1) q666 q548)
   let q672 := Oom.dot (Int.ofNat 1000120) Oom.dotU (Oom.dot (Int.ofNat 1) q666 q550)
   have q686 := Oom.fuse_right _ _ _ _ _ _ q83 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q687 := Oom.fuse_left _ _ _ _ _ _ q686 q542 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q688 := Oom.fuse_cancel _ _ _ _ _ _ q687 q666 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q689 := Oom.fuse_both _ _ _ _ _ _ q688 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q691 := Oom.fuse_both _ _ _ _ _ _ q569 q54 (Int.ofNat 20000) (Int.ofNat 1) (Int.ofNat 20001) rfl
   have q692 := Oom.fuse_left _ _ _ _ _ _ q691 q107 (Int.negSucc 19999) (Int.negSucc 19999) rfl
   have q693 := Oom.fuse_left _ _ _ _ _ _ q692 q160 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q694 := Oom.fuse_left _ _ _ _ _ _ q693 q542 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q695 := Oom.fuse_cancel _ _ _ _ _ _ q694 q666 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q696 := Oom.fuse_both _ _ _ _ _ _ q695 Oom.dotU (Int.ofNat 25) (Int.ofNat 0) (Int.ofNat 25) rfl
   have q698 := Oom.fuse_both _ _ _ _ _ _ q83 q54 (Int.ofNat 20000) (Int.ofNat 1) (Int.ofNat 20001) rfl
   have q699 := Oom.fuse_left _ _ _ _ _ _ q698 q107 (Int.negSucc 19999) (Int.negSucc 19999) rfl
   have q700 := Oom.fuse_left _ _ _ _ _ _ q699 q160 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q701 := Oom.fuse_left _ _ _ _ _ _ q700 q542 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q702 := Oom.fuse_cancel _ _ _ _ _ _ q701 q666 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q703 := Oom.fuse_both _ _ _ _ _ _ q702 Oom.dotU (Int.ofNat 1000120) (Int.ofNat 0) (Int.ofNat 1000120) rfl
   have q708 := fun (q665 : Oom.Miss false q667 → False)
     (q668 : Oom.Miss true q670 → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q549 → Oom.Miss true q468 → Oom.Miss true q671 → Oom.Miss true q392 → Oom.Miss true q471 → Oom.Miss true q551 → Oom.Miss true q472 → Oom.Miss true q672 → False)
     (q673 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q542 q55))) (q674 : Oom.Miss true q387) (q675 : Oom.Miss true q547) (q676 : Oom.Miss true q549) (q677 : Oom.Miss true q468) (q678 : Oom.Miss true (Oom.dot
     (Int.ofNat 25) Oom.dotU (Oom.dot (Int.negSucc 0) q542 (Oom.dot (Int.negSucc 103) q160 q469)))) (q679 : Oom.Miss true q392) (q680 : Oom.Miss true q471) (q681 : Oom.Miss true q551) (q682 : Oom.Miss true q472) (q683 : Oom.Miss true
     (Oom.dot (Int.ofNat 1000120) Oom.dotU (Oom.dot (Int.negSucc 0) q542 (Oom.dot (Int.negSucc 103) q160 q473)))) => have q706 := (fun (q685 : Oom.Holds false q667) =>
     have q690 := (Oom.fuse_pos _ _ _ _ _ _ q689 rfl rfl rfl true _ q673 q685 :); have q697 := (Oom.fuse_pos _ _ _ _ _ _ q696 rfl rfl rfl true _ q678 q685 :); have q704 := (Oom.fuse_pos _ _ _ _ _ _ q703 rfl rfl rfl true _ q683 q685 :);
     (q668 q690 q674 q675 q676 q677 q697 q679 q680 q681 q682 q704 :) :); (Oom.pivot _ _ (fun (q684 : Oom.Miss false q667) => q665 q684) q706 :)
   have q709 := Oom.fuse_right _ _ _ _ _ _ q74 q54 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q710 := Oom.fuse_left _ _ _ _ _ _ q709 (Oom.L (2 ^ c.R0) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q711 := Oom.fuse_cancel _ _ _ _ _ _ q710 q666 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q712 := Oom.fuse_both _ _ _ _ _ _ q711 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q713 := Oom.fuse_cancel _ _ _ _ _ _ q83 q54 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q714 := Oom.fuse_cancel _ _ _ _ _ _ q713 (Oom.L (2 ^ c.R0) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q715 := Oom.fuse_both _ _ _ _ _ _ q714 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q716 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R0 :))
   have q717 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R0)) q55) :) q716
   have q718 := Oom.fuse_pos _ _ _ _ _ _ q715 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q717
   have q719 := Oom.fuse_neg _ _ _ _ _ _ q712 rfl rfl rfl false false q718
   let q720 := Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R0)) Oom.dotZ
   have q721 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q666 q720))) _ (Oom.Laws.L_leRow _ _ (Scale.R0_upper c)) q719
   let q724 := Oom.dot (Int.ofNat 1) (Oom.L 1) q550
   let q725 := Oom.dot (Int.ofNat 1000104) Oom.dotU q724
   have q741 := Oom.fuse_left _ _ _ _ _ _ q576 q160 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q742 := Oom.fuse_left _ _ _ _ _ _ q741 q542 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q743 := Oom.fuse_cancel _ _ _ _ _ _ q742 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q744 := Oom.fuse_both _ _ _ _ _ _ q743 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) rfl
   have q746 := Oom.fuse_left _ _ _ _ _ _ q588 q160 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q747 := Oom.fuse_left _ _ _ _ _ _ q746 q542 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q748 := Oom.fuse_cancel _ _ _ _ _ _ q747 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q749 := Oom.fuse_both _ _ _ _ _ _ q748 Oom.dotU (Int.ofNat 1000104) (Int.ofNat 0) (Int.ofNat 1000104) rfl
   have q753 := fun (q722 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q723 : Oom.Miss true q670 → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true (Oom.dot
     (Int.ofNat 8) Oom.dotU q548) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) q548)) → Oom.Miss true q468 → Oom.Miss true q671 → Oom.Miss true q392 → Oom.Miss true q471 → Oom.Miss true q725 → Oom.Miss true q472 → Oom.Miss true q672 → False) (q726 : Oom.Miss true q670) (q727 : Oom.Miss true q387)
     (q728 : Oom.Miss true q547) (q729 : Oom.Miss true q549) (q730 : Oom.Miss true q468) (q731 : Oom.Miss true q671) (q732 : Oom.Miss true q392) (q733 : Oom.Miss true q471) (q734 : Oom.Miss true q551) (q735 : Oom.Miss true q472)
     (q736 : Oom.Miss true q672) => have q738 := (fun (q737 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q722 q737 :); have q740 := (Oom.weaken true true (Int.ofNat 8)
     (Int.ofNat 9) q548 rfl q729 :); have q752 := (fun (q739 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q745 := (Oom.fuse_pos _ _ _ _ _ _ q744 rfl rfl rfl true _ q729 q739 :);
     have q750 := (Oom.fuse_pos _ _ _ _ _ _ q749 rfl rfl rfl true _ q734 q739 :); (q723 q726 q727 q728 q740 q745 q730 q731 q732 q733 q750 q735 q736 :) :); (Oom.pivot _ _ q738 q752 :)
   have q754 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
   let q756 := Nat.card (Fin q3)
   let q757 := Oom.L q756
   let q758 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q757 q390)
   let q760 := Oom.dot (Int.ofNat 1) q757 q546
   let q761 := Oom.dot (Int.ofNat 8) Oom.dotU q760
   let q762 := Oom.dot (Int.ofNat 1) (Oom.L 1) q546
   let q763 := Oom.dot (Int.ofNat 1) q757 q762
   let q764 := Oom.dot (Int.ofNat 9) Oom.dotU q763
   let q765 := Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.ofNat 1) q757 q545)
   let q766 := Oom.dot (Int.ofNat 1) q666 q546
   let q767 := Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot (Int.ofNat 1) q757 q766)
   have q782 := Oom.fuse_right _ _ _ _ _ _ q569 q54 (Int.ofNat 20000) (Int.ofNat 20000) rfl
   have q783 := Oom.fuse_left _ _ _ _ _ _ q782 q107 (Int.negSucc 19999) (Int.negSucc 19999) rfl
   have q784 := Oom.fuse_left _ _ _ _ _ _ q783 q160 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q785 := Oom.fuse_left _ _ _ _ _ _ q784 q542 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q786 := Oom.fuse_cancel _ _ _ _ _ _ q785 q757 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q787 := Oom.fuse_both _ _ _ _ _ _ q786 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) rfl
   have q789 := Oom.fuse_left _ _ _ _ _ _ q785 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q790 := Oom.fuse_cancel _ _ _ _ _ _ q789 q757 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q791 := Oom.fuse_both _ _ _ _ _ _ q790 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q793 := Oom.fuse_cancel _ _ _ _ _ _ q784 q757 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q794 := Oom.fuse_both _ _ _ _ _ _ q793 Oom.dotU (Int.ofNat 10) (Int.ofNat 0) (Int.ofNat 10) rfl
   have q796 := Oom.fuse_left _ _ _ _ _ _ q785 q666 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q797 := Oom.fuse_cancel _ _ _ _ _ _ q796 q757 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q798 := Oom.fuse_both _ _ _ _ _ _ q797 Oom.dotU (Int.ofNat 25) (Int.ofNat 0) (Int.ofNat 25) (@Eq.refl ℤ (Int.ofNat 25))
   have q803 := fun (q755 : Oom.Miss false q758 → False)
     (q759 : Oom.Miss true q670 → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q765 → Oom.Miss true q767 → Oom.Miss true q392 → Oom.Miss true q471 → Oom.Miss true q725 → Oom.Miss true q472 → Oom.Miss true q672 → False)
     (q768 : Oom.Miss true q670) (q769 : Oom.Miss true q387) (q770 : Oom.Miss true q547) (q771 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU q548)) (q772 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) q548))) (q773 : Oom.Miss true q468) (q774 : Oom.Miss true q671) (q775 : Oom.Miss true q392) (q776 : Oom.Miss true q471) (q777 : Oom.Miss true q725) (q778 : Oom.Miss true q472) (q779 : Oom.Miss true q672) => have q801 := (fun
     (q781 : Oom.Holds false q758) => have q788 := (Oom.fuse_pos _ _ _ _ _ _ q787 rfl rfl rfl true _ q771 q781 :); have q792 := (Oom.fuse_pos _ _ _ _ _ _ q791 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q772 q781 :); have q795 := (Oom.fuse_pos _ _ _ _ _ _ q794 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q773 q781 :); have q799 := (Oom.fuse_pos _ _ _ _ _ _ q798 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q774 q781 :); (q759 q768 q769 q770 q788 q792 q795 q799 q775 q776 q777 q778 q779 :) :); (Oom.pivot _ _ (fun (q780 : Oom.Miss false q758) => q755 q780) q801 :)
   have q804 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q3))
   have q805 := Oom.fuse_right _ _ _ _ _ _ q74 q54 (Int.ofNat 20000) (Int.negSucc 19999) rfl
   have q806 := Oom.fuse_left _ _ _ _ _ _ q805 (Oom.L q3) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q807 := Oom.fuse_cancel _ _ _ _ _ _ q806 q757 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q808 := Oom.fuse_both _ _ _ _ _ _ q807 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q809 := Oom.eq_le q3 _ (@Eq.refl ℕ (c.r0 ^ shield 20000 :))
   have q810 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 20000 :)) _ (shield_eq 20000) (@Eq.refl Bool true)
   have q811 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20000)
   have q812 := Oom.fuse_right _ _ _ _ _ _ q811 q54 (Int.ofNat 20000) (Int.negSucc 0) rfl
   have q813 := Oom.fuse_left _ _ _ _ _ _ q812 (Oom.L c.r0) (Int.ofNat 20000) (Int.ofNat 1) rfl
   let q814 := Oom.L (c.r0 ^ shield 20000)
   have q815 := Oom.fuse_cancel _ _ _ _ _ _ q813 q814 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q816 := Oom.fuse_both _ _ _ _ _ _ q815 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q817 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
   have q818 := Oom.fuse_cancel _ _ _ _ _ _ q710 (Oom.L c.r0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q819 := Oom.fuse_both _ _ _ _ _ _ q818 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q820 := Oom.fuse_neg _ _ _ _ _ _ q819 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q718
   have q821 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.r0) q720))) _ q817 q820
   have q822 := Oom.fuse_cancel _ _ _ _ _ _ q713 (Oom.L c.r0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q823 := Oom.fuse_both _ _ _ _ _ _ q822 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q824 := Oom.fuse_pos _ _ _ _ _ _ q823 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q821)
   have q825 := Oom.fuse_neg _ _ _ _ _ _ q816 rfl rfl rfl false false q824
   have q826 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000) (Int.ofNat 20000000000000000000000000000000000000001)
   have q827 := Oom.fuse_cancel _ _ _ _ _ _ q826 q54 (Int.negSucc 19999) (Int.ofNat 1) rfl
   have q828 := Oom.fuse_both _ _ _ _ _ _ q827 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
   have q829 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q73 q105)
   have q830 := Oom.fuse_pos _ _ _ _ _ _ q828 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q829
   have q831 := Oom.fuse_cancel _ _ _ _ _ _ q805 q814 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q832 := Oom.fuse_both _ _ _ _ _ _ q831 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q833 := Oom.fuse_neg _ _ _ _ _ _ q832 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q830
   have q834 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q814 (Oom.dot (Int.ofNat 20000) (Oom.L c.r0) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q814 Oom.dotZ))) _ q810 q825 q833
   have q835 := Oom.fuse_cancel _ _ _ _ _ _ q83 q54 (Int.negSucc 19999) (Int.ofNat 20000) rfl
   have q836 := Oom.fuse_cancel _ _ _ _ _ _ q835 q814 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q837 := Oom.fuse_both _ _ _ _ _ _ q836 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q838 := Oom.fuse_pos _ _ _ _ _ _ q837 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q834)
   have q839 := Oom.fuse_left _ _ _ _ _ _ q805 q814 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q840 := Oom.fuse_cancel _ _ _ _ _ _ q839 (Oom.L q3) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q841 := Oom.fuse_both _ _ _ _ _ _ q840 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q842 := Oom.fuse_neg _ _ _ _ _ _ q841 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q838
   have q843 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) (Oom.dot (Int.ofNat 1) q814 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q809) q842
   have q844 := Oom.fuse_cancel _ _ _ _ _ _ q835 (Oom.L q3) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q845 := Oom.fuse_both _ _ _ _ _ _ q844 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q846 := Oom.fuse_pos _ _ _ _ _ _ q845 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q843)
   have q847 := Oom.fuse_neg _ _ _ _ _ _ q808 rfl rfl rfl false false q846
   have q848 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q757 (Oom.dot (Int.ofNat 1) (Oom.L q3) Oom.dotZ)))) _ q804 q847
   let q850 := 1 + q14
   let q851 := 2 ^ shield 1000100 * q850
   let q852 := Oom.L q851
   let q853 := Oom.dot (Int.ofNat 20000) q54 q39
   let q854 := Oom.dot (Int.ofNat 1000101) Oom.dotU (Oom.dot (Int.negSucc 0) q852 q853)
   let q856 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q852 q465)
   let q857 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q852 q545)
   let q858 := Oom.dot (Int.ofNat 15) Oom.dotU q724
   let q859 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q852 q762)
   let q860 := Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.ofNat 1) q852 q766)
   have q875 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.V q38) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q876 := Oom.fuse_right _ _ _ _ _ _ q875 q54 (Int.ofNat 20000) (Int.ofNat 20000) rfl
   have q877 := Oom.fuse_left _ _ _ _ _ _ q876 q107 (Int.negSucc 19999) (Int.negSucc 19999) rfl
   have q878 := Oom.fuse_cancel _ _ _ _ _ _ q877 q852 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q879 := Oom.fuse_both _ _ _ _ _ _ q878 Oom.dotU (Int.ofNat 6) (Int.ofNat 1000101) (Int.ofNat 1000107) rfl
   have q881 := Oom.fuse_left _ _ _ _ _ _ q877 q160 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q882 := Oom.fuse_cancel _ _ _ _ _ _ q881 q852 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q883 := Oom.fuse_both _ _ _ _ _ _ q882 Oom.dotU (Int.ofNat 6) (Int.ofNat 1000101) (Int.ofNat 1000107) rfl
   have q886 := Oom.fuse_left _ _ _ _ _ _ q881 q542 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q887 := Oom.fuse_left _ _ _ _ _ _ q886 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q888 := Oom.fuse_cancel _ _ _ _ _ _ q887 q852 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q889 := Oom.fuse_both _ _ _ _ _ _ q888 Oom.dotU (Int.ofNat 3) (Int.ofNat 1000101) (Int.ofNat 1000104) rfl
   have q891 := Oom.fuse_left _ _ _ _ _ _ q886 q666 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q892 := Oom.fuse_cancel _ _ _ _ _ _ q891 q852 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q893 := Oom.fuse_both _ _ _ _ _ _ q892 Oom.dotU (Int.ofNat 19) (Int.ofNat 1000101) (Int.ofNat 1000120) (@Eq.refl ℤ (Int.ofNat 1000120))
   have q898 := fun (q849 : Oom.Miss false q854 → False)
     (q855 : Oom.Miss true q670 → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q765 → Oom.Miss true q767 → Oom.Miss true q856 → Oom.Miss true q857 → Oom.Miss true q858 → Oom.Miss true q472 → Oom.Miss true q859 → Oom.Miss true q860 → False)
     (q861 : Oom.Miss true q670) (q862 : Oom.Miss true q387) (q863 : Oom.Miss true q547) (q864 : Oom.Miss true q761) (q865 : Oom.Miss true q764) (q866 : Oom.Miss true q765) (q867 : Oom.Miss true q767) (q868 : Oom.Miss true q392)
     (q869 : Oom.Miss true q471) (q870 : Oom.Miss true q725) (q871 : Oom.Miss true q472) (q872 : Oom.Miss true q672) => have q885 := (Oom.weaken true true (Int.ofNat 15) (Int.ofNat 1000104) q724 rfl q870 :); have q896 := (fun
     (q874 : Oom.Holds false q854) => have q880 := (Oom.fuse_pos _ _ _ _ _ _ q879 rfl rfl rfl true _ q868 q874 :); have q884 := (Oom.fuse_pos _ _ _ _ _ _ q883 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q869 q874 :); have q890 := (Oom.fuse_pos _ _ _ _ _ _ q889 rfl rfl rfl true _ q870 q874 :); have q894 := (Oom.fuse_pos _ _ _ _ _ _ q893 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q872 q874 :); (q855 q861 q862 q863 q864 q865 q866 q867 q880 q884 q885 q871 q890 q894 :) :); (Oom.pivot _ _ (fun (q873 : Oom.Miss false q854) => q849 q873) q896 :)
   let q900 := Oom.L q850
   have q903 := fun (q899 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q852 (Oom.dot (Int.ofNat 1) q900 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1000100)) Oom.dotZ)))) :)) (q901 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q852 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q851)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q852 _ _ _ (@Oom.Order.step _ _ _ q900 _ _ rfl) rfl) q899) q901
   have q904 := Oom.fuse_right _ _ _ _ _ _ q74 (Oom.V q38) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q905 := Oom.fuse_right _ _ _ _ _ _ q904 q54 (Int.ofNat 20000) (Int.negSucc 19999) rfl
   have q906 := Oom.fuse_left _ _ _ _ _ _ q905 (Oom.L (2 ^ shield 1000100) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q907 := Oom.fuse_left _ _ _ _ _ _ q906 q900 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q908 := Oom.fuse_cancel _ _ _ _ _ _ q907 q852 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q909 := Oom.fuse_both _ _ _ _ _ _ q908 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000101) (Int.negSucc 1000100) rfl
   have q910 := Oom.fuse_cancel _ _ _ _ _ _ q875 q54 (Int.negSucc 19999) (Int.ofNat 20000) rfl
   have q911 := Oom.fuse_left _ _ _ _ _ _ q910 (Oom.L (2 ^ shield 1000100) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q912 := Oom.fuse_cancel _ _ _ _ _ _ q911 q900 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q913 := Oom.fuse_both _ _ _ _ _ _ q912 Oom.dotU (Int.negSucc 1000100) (Int.ofNat 1) (Int.negSucc 1000099) (@Eq.refl ℤ (Int.negSucc 1000099))
   have q914 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 1000100 :))
   have q915 := And.left (Oom.Laws.V_num _ _ (shield_eq 1000100))
   have q916 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1000100) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000100)) Oom.dotZ)) q915
   have q917 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.V (shield 1000100)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q918 := Oom.fuse_both _ _ _ _ _ _ q917 Oom.dotU (Int.negSucc 1000099) (Int.ofNat 1000100) (Int.ofNat 0) rfl
   have q919 := Oom.fuse_pos _ _ _ _ _ _ q918 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q916
   have q920 := Oom.fuse_left _ _ _ _ _ _ q74 (Oom.V (shield 1000100)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q921 := Oom.fuse_cancel _ _ _ _ _ _ q920 (Oom.L (2 ^ shield 1000100) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q922 := Oom.fuse_both _ _ _ _ _ _ q921 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000100) (Int.negSucc 1000099) (@Eq.refl ℤ (Int.negSucc 1000099))
   have q923 := Oom.fuse_neg _ _ _ _ _ _ q922 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q919
   have q924 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000100)) (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000100)) Oom.dotZ))) :) _ q914 q923
   have q925 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L (2 ^ shield 1000100) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q926 := Oom.fuse_both _ _ _ _ _ _ q925 Oom.dotU (Int.negSucc 1000099) (Int.ofNat 1000100) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q927 := Oom.fuse_pos _ _ _ _ _ _ q926 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q924)
   have q928 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q850))
   have q929 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000) (Int.ofNat 1)
   have q930 := Oom.fuse_left _ _ _ _ _ _ q929 (Oom.V q38) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q931 := Oom.fuse_cancel _ _ _ _ _ _ q930 q54 (Int.negSucc 19999) (Int.ofNat 1) rfl
   have q932 := Oom.fuse_both _ _ _ _ _ _ q931 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 19999999999999999999999999999999999999999) rfl
   have q933 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20000000000000000000000000000000000000000)
   have q934 := Oom.fuse_cancel _ _ _ _ _ _ q933 (Oom.V q38) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q935 := Oom.fuse_both _ _ _ _ _ _ q934 Oom.dotU (Int.negSucc 19999999999999999999999999999999999999999) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q936 := Oom.fuse_pos _ _ _ _ _ _ q935 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor q38))
   have q937 := Oom.fuse_pos _ _ _ _ _ _ q932 rfl rfl rfl true _ q936 q829
   have q938 := Oom.fuse_left _ _ _ _ _ _ q569 q54 (Int.negSucc 19999) (Int.negSucc 19999) rfl
   have q939 := Oom.fuse_cancel _ _ _ _ _ _ q938 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q940 := Oom.fuse_both _ _ _ _ _ _ q939 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q941 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q754
   have q942 := Oom.fuse_pos _ _ _ _ _ _ q940 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q937 q941
   have q943 := Oom.fuse_left _ _ _ _ _ _ q905 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q944 := Oom.fuse_cancel _ _ _ _ _ _ q943 q900 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q945 := Oom.fuse_both _ _ _ _ _ _ q944 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q946 := Oom.fuse_neg _ _ _ _ _ _ q945 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q942
   let q948 := Nat.card (Fin f.b)
   let q949 := Oom.L (q756 * q948)
   let q950 := Oom.L q948
   have q953 := fun (q947 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q949 (Oom.dot (Int.ofNat 1) q950 (Oom.dot (Int.ofNat 1) q757 Oom.dotZ))))) (q951 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q949 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q756 q948 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q949 _ _ _ (@Oom.Order.step _ _ q757 q950 _ _ rfl) rfl) q947) q951
   have q954 := Oom.fuse_left _ _ _ _ _ _ q905 q757 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q955 := Oom.fuse_left _ _ _ _ _ _ q954 q950 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q956 := Oom.fuse_cancel _ _ _ _ _ _ q955 q949 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q957 := Oom.fuse_both _ _ _ _ _ _ q956 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q958 := Oom.fuse_left _ _ _ _ _ _ q875 q54 (Int.negSucc 19999) (Int.negSucc 19999) rfl
   have q959 := Oom.fuse_left _ _ _ _ _ _ q958 q757 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q960 := Oom.fuse_cancel _ _ _ _ _ _ q959 q950 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q961 := Oom.fuse_both _ _ _ _ _ _ q960 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q962 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin f.b))
   have q963 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.b_eq c f))
   have q964 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ f.d :))
   have q965 := Oom.fuse_left _ _ _ _ _ _ q904 (Oom.V f.d) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q966 := Oom.L (2 ^ f.d)
   have q967 := Oom.fuse_cancel _ _ _ _ _ _ q965 q966 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q968 := Oom.fuse_both _ _ _ _ _ _ q967 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q969 := Oom.fuse_cancel _ _ _ _ _ _ q875 (Oom.V f.d) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q970 := Oom.fuse_both _ _ _ _ _ _ q969 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q971 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V f.d) q39)) q308
   have q972 := Oom.fuse_pos _ _ _ _ _ _ q970 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q971
   have q973 := Oom.fuse_neg _ _ _ _ _ _ q968 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q972
   have q974 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q966 (Oom.dot (Int.ofNat 1) (Oom.V f.d) Oom.dotZ)))) _ q964 q973
   have q975 := Oom.fuse_cancel _ _ _ _ _ _ q875 q966 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q976 := Oom.fuse_both _ _ _ _ _ _ q975 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q977 := Oom.fuse_pos _ _ _ _ _ _ q976 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q974)
   have q978 := Oom.fuse_left _ _ _ _ _ _ q904 q966 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q979 := Oom.L f.b
   have q980 := Oom.fuse_cancel _ _ _ _ _ _ q978 q979 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q981 := Oom.fuse_both _ _ _ _ _ _ q980 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q982 := Oom.fuse_neg _ _ _ _ _ _ q981 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q977
   have q983 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q979 (Oom.dot (Int.ofNat 1) q966 Oom.dotZ)))) _ q963 q982
   have q984 := Oom.fuse_cancel _ _ _ _ _ _ q875 q979 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q985 := Oom.fuse_both _ _ _ _ _ _ q984 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q986 := Oom.fuse_pos _ _ _ _ _ _ q985 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q983)
   have q987 := Oom.fuse_left _ _ _ _ _ _ q904 q979 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q988 := Oom.fuse_cancel _ _ _ _ _ _ q987 q950 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q989 := Oom.fuse_both _ _ _ _ _ _ q988 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q990 := Oom.fuse_neg _ _ _ _ _ _ q989 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q986
   have q991 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q950 (Oom.dot (Int.ofNat 1) q979 Oom.dotZ)))) _ q962 q990
   have q992 := Oom.fuse_pos _ _ _ _ _ _ q961 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ q758 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q390 _ q835 q757 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ q758 q848)) (Oom.FM.Forward.toHolds _ _ q991)
   have q993 := Oom.fuse_neg _ _ _ _ _ _ q957 rfl rfl rfl false false q992
   have q994 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20000000000000000000000000000000000000001)
   have q995 := Oom.fuse_cancel _ _ _ _ _ _ q994 (Oom.V q38) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q996 := Oom.fuse_both _ _ _ _ _ _ q995 Oom.dotU (Int.negSucc 20000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q997 := Oom.fuse_pos _ _ _ _ _ _ q996 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor q38))
   have q998 := Oom.fuse_both _ _ _ _ _ _ q931 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 20000000000000000000000000000000000000000) rfl
   have q999 := Oom.fuse_pos _ _ _ _ _ _ q998 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q997 q829
   have q1000 := Oom.fuse_cancel _ _ _ _ _ _ q905 q949 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1001 := Oom.fuse_both _ _ _ _ _ _ q1000 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1002 := Oom.fuse_neg _ _ _ _ _ _ q1001 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q999
   have q1003 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q953 q993 q1002)
   have q1004 := Oom.fuse_cancel _ _ _ _ _ _ q910 q949 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1005 := Oom.fuse_both _ _ _ _ _ _ q1004 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1006 := Oom.fuse_pos _ _ _ _ _ _ q1005 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1003
   let q1007 := Oom.L q14
   have q1008 := Oom.fuse_left _ _ _ _ _ _ q905 q949 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1009 := Oom.fuse_cancel _ _ _ _ _ _ q1008 q1007 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1010 := Oom.fuse_both _ _ _ _ _ _ q1009 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1011 := Oom.fuse_neg _ _ _ _ _ _ q1010 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1006
   have q1012 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1007 (Oom.dot (Int.ofNat 1) q949 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q14 _ (@Oom.eq_le q14 _ (@Nat.card_prod _ _))) q1011
   have q1013 := Oom.fuse_cancel _ _ _ _ _ _ q910 q1007 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1014 := Oom.fuse_both _ _ _ _ _ _ q1013 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1015 := Oom.fuse_pos _ _ _ _ _ _ q1014 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1012)
   have q1016 := Oom.fuse_left _ _ _ _ _ _ q905 q1007 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1017 := Oom.fuse_cancel _ _ _ _ _ _ q1016 q900 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1018 := Oom.fuse_both _ _ _ _ _ _ q1017 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1019 := Oom.fuse_neg _ _ _ _ _ _ q1018 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1015
   let q1020 := Oom.dot (Int.ofNat 1) q1007 Oom.dotZ
   have q1021 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q900 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q900 q1020))) _ q928 q946 q1019
   have q1022 := Oom.fuse_pos _ _ _ _ _ _ q913 rfl rfl rfl true _ q927 (Oom.FM.Forward.toHolds _ _ q1021)
   have q1023 := Oom.fuse_neg _ _ _ _ _ _ q909 rfl rfl rfl false false q1022
   have q1024 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20000000000000000000000000000000001000102)
   have q1025 := Oom.fuse_cancel _ _ _ _ _ _ q1024 (Oom.V q38) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1026 := Oom.fuse_both _ _ _ _ _ _ q1025 Oom.dotU (Int.negSucc 20000000000000000000000000000000001000101) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1027 := Oom.fuse_pos _ _ _ _ _ _ q1026 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor q38))
   have q1028 := Oom.fuse_both _ _ _ _ _ _ q931 Oom.dotU (Int.negSucc 1000101) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 20000000000000000000000000000000001000101) rfl
   have q1029 := Oom.fuse_pos _ _ _ _ _ _ q1028 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1027 q829
   have q1030 := Oom.fuse_cancel _ _ _ _ _ _ q905 q852 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1031 := Oom.fuse_both _ _ _ _ _ _ q1030 Oom.dotU (Int.negSucc 0) (Int.ofNat 1000101) (Int.negSucc 1000101) (@Eq.refl ℤ (Int.negSucc 1000101))
   have q1032 := Oom.fuse_neg _ _ _ _ _ _ q1031 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1029
   let q1034 := Oom.L (Nat.clog 2 q3)
   let q1035 := Oom.dot (Int.ofNat 1) q666 Oom.dotZ
   let q1036 := Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q1034 q1035)
   let q1038 := Oom.dot (Int.ofNat 1) q1034 q760
   let q1039 := Oom.dot (Int.ofNat 10) Oom.dotU q1038
   have q1056 := Oom.fuse_left _ _ _ _ _ _ q570 q160 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1057 := Oom.fuse_left _ _ _ _ _ _ q1056 q542 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1058 := Oom.fuse_right _ _ _ _ _ _ q1057 q666 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1059 := Oom.fuse_left _ _ _ _ _ _ q1058 q757 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1060 := Oom.fuse_cancel _ _ _ _ _ _ q1059 q1034 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1061 := Oom.fuse_both _ _ _ _ _ _ q1060 Oom.dotU (Int.ofNat 10) (Int.ofNat 15) (Int.ofNat 25) rfl
   have q1065 := fun (q1033 : Oom.Miss false q1036 → False)
     (q1037 : Oom.Miss true q670 → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q765 → Oom.Miss true q1039 → Oom.Miss true q856 → Oom.Miss true q857 → Oom.Miss true q858 → Oom.Miss true q472 → Oom.Miss true q859 → Oom.Miss true q860 → False)
     (q1040 : Oom.Miss true q670) (q1041 : Oom.Miss true q387) (q1042 : Oom.Miss true q547) (q1043 : Oom.Miss true q761) (q1044 : Oom.Miss true q764) (q1045 : Oom.Miss true q765) (q1046 : Oom.Miss true q767) (q1047 : Oom.Miss true q856)
     (q1048 : Oom.Miss true q857) (q1049 : Oom.Miss true q858) (q1050 : Oom.Miss true q472) (q1051 : Oom.Miss true q859) (q1052 : Oom.Miss true q860) => have q1054 := (fun (q1053 : Oom.Miss false q1036) => q1033 q1053 :); have q1064 := (fun
     (q1055 : Oom.Holds false q1036) => have q1062 := (Oom.fuse_pos _ _ _ _ _ _ q1061 rfl rfl rfl true _ q1046 q1055 :); (q1037 q1040 q1041 q1042 q1043 q1044 q1045 q1062 q1047 q1048 q1049 q1050 q1051 q1052 :) :);
     (Oom.pivot _ _ q1054 q1064 :)
   have q1066 := Oom.fuse_right _ _ _ _ _ _ q74 q666 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q1067 := Oom.L (Nat.clog 2 (c.r0 ^ shield 20000))
   have q1068 := Oom.fuse_left _ _ _ _ _ _ q1066 q1067 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1069 := Oom.fuse_cancel _ _ _ _ _ _ q1068 q1034 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1070 := Oom.fuse_both _ _ _ _ _ _ q1069 Oom.dotU (Int.ofNat 0) (Int.ofNat 15) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
   let q1072 := Oom.L (Nat.clog 2 c.r0 * shield 20000)
   have q1075 := fun (q1071 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1072 (Oom.dot (Int.ofNat 1) (Oom.L (shield 20000)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.r0)) Oom.dotZ))))) (q1073 : Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1072 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1072 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1071) q1073
   have q1076 := Oom.fuse_left _ _ _ _ _ _ q1066 (Oom.L (Nat.clog 2 c.r0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1077 := Oom.fuse_left _ _ _ _ _ _ q1076 (Oom.L (shield 20000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1078 := Oom.fuse_cancel _ _ _ _ _ _ q1077 q1072 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1079 := Oom.fuse_both _ _ _ _ _ _ q1078 Oom.dotU (Int.ofNat 0) (Int.ofNat 15) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
   have q1080 := Oom.fuse_left _ _ _ _ _ _ q83 q666 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1081 := Oom.fuse_left _ _ _ _ _ _ q1080 (Oom.L (Nat.clog 2 c.r0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1082 := Oom.fuse_cancel _ _ _ _ _ _ q1081 (Oom.L (shield 20000)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1083 := Oom.fuse_both _ _ _ _ _ _ q1082 Oom.dotU (Int.negSucc 14) (Int.ofNat 15) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1084 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
   have q1085 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.R0))
   have q1086 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 ^ c.R0))) q1035) :) q1085
   have q1087 := Oom.fuse_cancel _ _ _ _ _ _ q83 q666 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1088 := Oom.fuse_cancel _ _ _ _ _ _ q1087 (Oom.L (Nat.clog 2 (2 ^ c.R0)) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1089 := Oom.fuse_both _ _ _ _ _ _ q1088 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1090 := Oom.fuse_pos _ _ _ _ _ _ q1089 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1086
   have q1091 := Oom.fuse_left _ _ _ _ _ _ q1066 (Oom.L (Nat.clog 2 (2 ^ c.R0)) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1092 := Oom.fuse_cancel _ _ _ _ _ _ q1091 (Oom.L (Nat.clog 2 c.r0)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1093 := Oom.fuse_both _ _ _ _ _ _ q1092 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1094 := Oom.fuse_neg _ _ _ _ _ _ q1093 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1090
   have q1095 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.r0)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (2 ^ c.R0))) Oom.dotZ))) :) _
     (Oom.Laws.L_leRow _ _ q1084) q1094
   have q1096 := Oom.fuse_cancel _ _ _ _ _ _ q1087 (Oom.L (Nat.clog 2 c.r0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1097 := Oom.fuse_both _ _ _ _ _ _ q1096 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1098 := Oom.fuse_pos _ _ _ _ _ _ q1097 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1095)
   have q1099 := Oom.fuse_pos _ _ _ _ _ _ q1083 rfl rfl rfl true _ q1098 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 20000 (shield_eq 20000) 15 (@Eq.refl Bool true)))
   have q1100 := Oom.fuse_neg _ _ _ _ _ _ q1079 rfl rfl rfl false false q1099
   have q1101 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 134)
   have q1102 := Oom.fuse_cancel _ _ _ _ _ _ q1101 q666 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1103 := Oom.fuse_both _ _ _ _ _ _ q1102 Oom.dotU (Int.negSucc 15) (Int.negSucc 117) (Int.negSucc 0) rfl
   let q1105 := Oom.L (shield 1000000000000000000 * c.M)
   have q1107 := fun (q1104 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q666 (Oom.dot (Int.negSucc 0) q1105 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q1105 q666 _ _ rfl) q1104)
   have q1112 := fun (q1108 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1105 (Oom.dot (Int.negSucc 0) (Oom.L c.M) (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))))
     (q1109 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (q1110 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L c.M) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1105 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1108) q1109 q1110
   have q1113 := Oom.fuse_left _ _ _ _ _ _ q74 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1114 := Oom.fuse_left _ _ _ _ _ _ q1113 (Oom.L c.M) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1115 := Oom.fuse_cancel _ _ _ _ _ _ q1114 q1105 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1116 := Oom.fuse_both _ _ _ _ _ _ q1115 Oom.dotU (Int.ofNat 0) (Int.negSucc 117) (Int.ofNat 118) (@Eq.refl ℤ (Int.ofNat 118))
   have q1119 := fun (q1117 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.M) (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.M_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q1117)
   have q1120 := Oom.fuse_cancel _ _ _ _ _ _ q1113 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1121 := Oom.fuse_both _ _ _ _ _ _ q1120 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
   have q1122 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1123 := Oom.fuse_both _ _ _ _ _ _ q1122 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
   have q1124 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
   have q1125 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q1124
   have q1126 := Oom.fuse_pos _ _ _ _ _ _ q1123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1125
   have q1127 := Oom.fuse_neg _ _ _ _ _ _ q1121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1126
   have q1128 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1119 q1127)
   have q1129 := Oom.fuse_left _ _ _ _ _ _ q83 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1130 := Oom.fuse_cancel _ _ _ _ _ _ q1129 (Oom.L c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1131 := Oom.fuse_both _ _ _ _ _ _ q1130 Oom.dotU (Int.ofNat 118) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
   have q1132 := Oom.fuse_pos _ _ _ _ _ _ q1131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1126 q1128
   have q1133 := Oom.fuse_neg _ _ _ _ _ _ q1116 rfl rfl rfl false false q1132
   have q1134 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
   have q1135 := Oom.fuse_cancel _ _ _ _ _ _ q1134 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1136 := Oom.fuse_both _ _ _ _ _ _ q1135 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q1137 := Oom.fuse_pos _ _ _ _ _ _ q1136 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1125
   let q1138 := Oom.dot (Int.negSucc 117) Oom.dotU (Oom.dot (Int.ofNat 1) q1105 Oom.dotZ)
   have q1139 := Oom.FM.Forward.constImp (Oom.Miss false q1138) _ q1137
   have q1140 := Oom.fuse_cancel _ _ _ _ _ _ q1134 (Oom.L c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1141 := Oom.fuse_both _ _ _ _ _ _ q1140 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q1142 := Oom.fuse_pos _ _ _ _ _ _ q1141 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1128
   have q1143 := Oom.FM.Forward.constImp (Oom.Miss false q1138) _ q1142
   have q1144 := Oom.FM.Forward.lift3 _ _ _ _ q1112 q1133 q1139 q1143
   have q1145 := Oom.fuse_cancel _ _ _ _ _ _ q83 q1105 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1146 := Oom.fuse_both _ _ _ _ _ _ q1145 Oom.dotU (Int.ofNat 118) (Int.negSucc 117) (Int.ofNat 0) rfl
   have q1147 := Oom.fuse_pos _ _ _ _ _ _ q1146 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1144)
   have q1148 := Oom.fuse_left _ _ _ _ _ _ q74 q1105 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1149 := Oom.fuse_cancel _ _ _ _ _ _ q1148 q666 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1150 := Oom.fuse_both _ _ _ _ _ _ q1149 Oom.dotU (Int.ofNat 0) (Int.negSucc 117) (Int.ofNat 118) (@Eq.refl ℤ (Int.ofNat 118))
   have q1151 := Oom.fuse_neg _ _ _ _ _ _ q1150 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1147
   have q1152 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1107 q1151)
   have q1153 := Oom.fuse_pos _ _ _ _ _ _ q1103 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1152
   have q1154 := Oom.fuse_cancel _ _ _ _ _ _ q1066 q1072 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1155 := Oom.fuse_both _ _ _ _ _ _ q1154 Oom.dotU (Int.negSucc 0) (Int.ofNat 15) (Int.negSucc 15) rfl
   have q1156 := Oom.fuse_neg _ _ _ _ _ _ q1155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1153
   have q1157 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1075 q1100 q1156)
   have q1158 := Oom.fuse_cancel _ _ _ _ _ _ q1087 q1072 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1159 := Oom.fuse_both _ _ _ _ _ _ q1158 Oom.dotU (Int.negSucc 14) (Int.ofNat 15) (Int.ofNat 0) rfl
   have q1160 := Oom.fuse_pos _ _ _ _ _ _ q1159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1157
   have q1161 := Oom.fuse_left _ _ _ _ _ _ q1066 q1072 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1162 := Oom.fuse_cancel _ _ _ _ _ _ q1161 q1067 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1163 := Oom.fuse_both _ _ _ _ _ _ q1162 Oom.dotU (Int.ofNat 0) (Int.ofNat 15) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
   have q1164 := Oom.fuse_neg _ _ _ _ _ _ q1163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1160
   have q1165 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1067 (Oom.dot (Int.ofNat 1) q1072 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.pow _ _)) q1164
   have q1166 := Oom.fuse_cancel _ _ _ _ _ _ q1087 q1067 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1167 := Oom.fuse_both _ _ _ _ _ _ q1166 Oom.dotU (Int.negSucc 14) (Int.ofNat 15) (Int.ofNat 0) rfl
   have q1168 := Oom.fuse_pos _ _ _ _ _ _ q1167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1165)
   have q1169 := Oom.fuse_neg _ _ _ _ _ _ q1070 rfl rfl rfl false false q1168
   have q1170 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1034 (Oom.dot (Int.ofNat 1) q1067 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.Push.cLog q3 _ q809)) q1169
   let q1172 := Oom.L (width (Fin q3))
   let q1173 := Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q1172 q1035)
   let q1175 := Oom.dot (Int.ofNat 1) q852 q546
   let q1176 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1172 q1175)
   have q1193 := Oom.fuse_left _ _ _ _ _ _ q1058 q852 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1194 := Oom.fuse_cancel _ _ _ _ _ _ q1193 q1172 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1195 := Oom.fuse_both _ _ _ _ _ _ q1194 Oom.dotU (Int.ofNat 4) (Int.ofNat 15) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
   have q1199 := fun (q1171 : Oom.Miss false q1173 → False)
     (q1174 : Oom.Miss true q670 → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q765 → Oom.Miss true q1039 → Oom.Miss true q856 → Oom.Miss true q857 → Oom.Miss true q858 → Oom.Miss true q472 → Oom.Miss true q859 → Oom.Miss true q1176 → False)
     (q1177 : Oom.Miss true q670) (q1178 : Oom.Miss true q387) (q1179 : Oom.Miss true q547) (q1180 : Oom.Miss true q761) (q1181 : Oom.Miss true q764) (q1182 : Oom.Miss true q765) (q1183 : Oom.Miss true q1039) (q1184 : Oom.Miss true q856)
     (q1185 : Oom.Miss true q857) (q1186 : Oom.Miss true q858) (q1187 : Oom.Miss true q472) (q1188 : Oom.Miss true q859) (q1189 : Oom.Miss true q860) => have q1191 := (fun (q1190 : Oom.Miss false q1173) => q1171 q1190 :); have q1198 := (fun
     (q1192 : Oom.Holds false q1173) => have q1196 := (Oom.fuse_pos _ _ _ _ _ _ q1195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1189 q1192 :);
     (q1174 q1177 q1178 q1179 q1180 q1181 q1182 q1183 q1184 q1185 q1186 q1187 q1188 q1196 :) :); (Oom.pivot _ _ q1191 q1198 :)
   have q1200 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin q3))
   have q1201 := Oom.fuse_left _ _ _ _ _ _ q1066 q1034 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1202 := Oom.fuse_cancel _ _ _ _ _ _ q1201 q1172 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1203 := Oom.fuse_both _ _ _ _ _ _ q1202 Oom.dotU (Int.ofNat 0) (Int.ofNat 15) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
   have q1204 := Oom.fuse_cancel _ _ _ _ _ _ q1087 q1034 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1205 := Oom.fuse_both _ _ _ _ _ _ q1204 Oom.dotU (Int.negSucc 14) (Int.ofNat 15) (Int.ofNat 0) rfl
   have q1206 := Oom.fuse_pos _ _ _ _ _ _ q1205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1170)
   have q1207 := Oom.fuse_neg _ _ _ _ _ _ q1203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1206
   let q1208 := Oom.dot (Int.ofNat 1) q1034 Oom.dotZ
   have q1209 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1172 q1208))) _ q1200 q1207
   let q1211 := Oom.L (Nat.clog 2 f.b)
   let q1212 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1211 q607)
   let q1214 := Oom.dot (Int.ofNat 1) q1211 q760
   let q1215 := Oom.dot (Int.ofNat 10) Oom.dotU q1214
   have q1232 := Oom.fuse_cancel _ _ _ _ _ _ q1056 q542 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1233 := Oom.fuse_left _ _ _ _ _ _ q1232 q757 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1234 := Oom.fuse_cancel _ _ _ _ _ _ q1233 q1211 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1235 := Oom.fuse_both _ _ _ _ _ _ q1234 Oom.dotU (Int.ofNat 10) (Int.ofNat 0) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
   have q1239 := fun (q1210 : Oom.Miss false q1212 → False)
     (q1213 : Oom.Miss true q670 → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q765 → Oom.Miss true q1215 → Oom.Miss true q1039 → Oom.Miss true q856 → Oom.Miss true q857 → Oom.Miss true q858 → Oom.Miss true q472 → Oom.Miss true q859 → Oom.Miss true q1176 → False)
     (q1216 : Oom.Miss true q670) (q1217 : Oom.Miss true q387) (q1218 : Oom.Miss true q547) (q1219 : Oom.Miss true q761) (q1220 : Oom.Miss true q764) (q1221 : Oom.Miss true q765) (q1222 : Oom.Miss true q1039) (q1223 : Oom.Miss true q856)
     (q1224 : Oom.Miss true q857) (q1225 : Oom.Miss true q858) (q1226 : Oom.Miss true q472) (q1227 : Oom.Miss true q859) (q1228 : Oom.Miss true q1176) => have q1230 := (fun (q1229 : Oom.Miss false q1212) => q1210 q1229 :);
     have q1238 := (fun (q1231 : Oom.Holds false q1212) => have q1236 := (Oom.fuse_pos _ _ _ _ _ _ q1235 rfl rfl rfl true _ q1221 q1231 :); (q1213 q1216 q1217 q1218 q1219 q1220 q1221 q1236 q1222 q1223 q1224 q1225 q1226 q1227 q1228 :) :);
     (Oom.pivot _ _ q1230 q1238 :)
   have q1240 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (@Focus.b_eq c f))
   have q1241 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two f.d))
   have q1242 := Oom.fuse_left _ _ _ _ _ _ q653 q635 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1243 := Oom.fuse_cancel _ _ _ _ _ _ q1242 (Oom.L (Nat.clog 2 (2 ^ f.d)) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1244 := Oom.fuse_both _ _ _ _ _ _ q1243 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1245 := Oom.fuse_cancel _ _ _ _ _ _ q657 q635 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1246 := Oom.fuse_both _ _ _ _ _ _ q1245 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1247 := Oom.fuse_pos _ _ _ _ _ _ q1246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q663)
   have q1248 := Oom.fuse_neg _ _ _ _ _ _ q1244 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1247
   have q1249 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 ^ f.d))) (Oom.dot (Int.ofNat 1) q635 Oom.dotZ))) :) _ q1241 q1248
   have q1250 := Oom.fuse_cancel _ _ _ _ _ _ q657 (Oom.L (Nat.clog 2 (2 ^ f.d)) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1251 := Oom.fuse_both _ _ _ _ _ _ q1250 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1252 := Oom.fuse_pos _ _ _ _ _ _ q1251 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1249)
   have q1253 := Oom.fuse_left _ _ _ _ _ _ q653 (Oom.L (Nat.clog 2 (2 ^ f.d)) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1254 := Oom.fuse_cancel _ _ _ _ _ _ q1253 q1211 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1255 := Oom.fuse_both _ _ _ _ _ _ q1254 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1256 := Oom.fuse_neg _ _ _ _ _ _ q1255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1252
   have q1257 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1211 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (2 ^ f.d))) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ q1240) q1256
   let q1259 := width (Fin f.b)
   let q1260 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1259) q607)
   have q1279 := Oom.fuse_left _ _ _ _ _ _ q1232 q852 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1280 := Oom.fuse_cancel _ _ _ _ _ _ q1279 (Oom.L q1259) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1281 := Oom.fuse_both _ _ _ _ _ _ q1280 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1286 := fun (q1258 : Oom.Miss false q1260 → False)
     (q1261 : Oom.Miss true q670 → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q765 → Oom.Miss true q1215 → Oom.Miss true q1039 → Oom.Miss true q856 → Oom.Miss true q857 → Oom.Miss true q858 → Oom.Miss true q472 → Oom.Miss true q859 → Oom.Miss true q1176 → Oom.Miss true
     (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q1259) q1175)) → False) (q1262 : Oom.Miss true q670) (q1263 : Oom.Miss true q387) (q1264 : Oom.Miss true q547) (q1265 : Oom.Miss true q761) (q1266 : Oom.Miss true q764)
     (q1267 : Oom.Miss true q765) (q1268 : Oom.Miss true q1215) (q1269 : Oom.Miss true q1039) (q1270 : Oom.Miss true q856) (q1271 : Oom.Miss true q857) (q1272 : Oom.Miss true q858) (q1273 : Oom.Miss true q472) (q1274 : Oom.Miss true q859)
     (q1275 : Oom.Miss true q1176) => have q1277 := (fun (q1276 : Oom.Miss false q1260) => q1258 q1276 :); have q1282 := (Oom.weaken true true (Int.ofNat 4) (Int.ofNat 6) (Oom.dot (Int.ofNat 1) q852 q545) rfl q1271 :); have q1285 := (fun
     (q1278 : Oom.Holds false q1260) => have q1283 := (Oom.fuse_pos _ _ _ _ _ _ q1281 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1282 q1278 :);
     (q1261 q1262 q1263 q1264 q1265 q1266 q1267 q1268 q1269 q1270 q1271 q1272 q1273 q1274 q1275 q1283 :) :); (Oom.pivot _ _ q1277 q1285 :)
   have q1287 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin f.b))
   have q1288 := Oom.fuse_left _ _ _ _ _ _ q653 q1211 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1289 := Oom.fuse_cancel _ _ _ _ _ _ q1288 (Oom.L q1259) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1290 := Oom.fuse_both _ _ _ _ _ _ q1289 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1291 := Oom.fuse_cancel _ _ _ _ _ _ q657 q1211 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1292 := Oom.fuse_both _ _ _ _ _ _ q1291 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1293 := Oom.fuse_pos _ _ _ _ _ _ q1292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1257)
   have q1294 := Oom.fuse_neg _ _ _ _ _ _ q1290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1293
   let q1295 := Oom.dot (Int.ofNat 1) q1211 Oom.dotZ
   have q1296 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1259) q1295))) _ q1287 q1294
   let q1298 := Oom.L (width (Fin q3) + q1259)
   let q1299 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1298 q1175)
   have q1320 := Oom.fuse_right _ _ _ _ _ _ q83 (Oom.V q38) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1321 := Oom.fuse_right _ _ _ _ _ _ q1320 q107 (Int.negSucc 19999) (Int.negSucc 19999) rfl
   have q1322 := Oom.fuse_right _ _ _ _ _ _ q1321 q160 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1323 := Oom.fuse_right _ _ _ _ _ _ q1322 q542 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1324 := Oom.fuse_right _ _ _ _ _ _ q1323 q852 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1325 := Oom.fuse_left _ _ _ _ _ _ q1324 q1172 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1326 := Oom.fuse_cancel _ _ _ _ _ _ q1325 q1298 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1327 := Oom.fuse_both _ _ _ _ _ _ q1326 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) rfl
   have q1329 := Oom.fuse_left _ _ _ _ _ _ q1324 (Oom.L q1259) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1330 := Oom.fuse_cancel _ _ _ _ _ _ q1329 q1298 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1331 := Oom.fuse_both _ _ _ _ _ _ q1330 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1334 := fun (q1297 : Oom.Miss true q670 → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q765 → Oom.Miss true q1215 → Oom.Miss true q1039 → Oom.Miss true q856 → Oom.Miss true q857 → Oom.Miss true q858 → Oom.Miss true q472 → Oom.Miss true q859 → Oom.Miss true q1299 → False)
     (q1300 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1298 (Oom.dot (Int.ofNat 1) q1172 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1298 (Oom.dot (Int.ofNat 1)
     (Oom.L q1259) Oom.dotZ))) → False) (q1301 : Oom.Miss true q670) (q1302 : Oom.Miss true q387) (q1303 : Oom.Miss true q547) (q1304 : Oom.Miss true q761) (q1305 : Oom.Miss true q764) (q1306 : Oom.Miss true q765)
     (q1307 : Oom.Miss true q1215) (q1308 : Oom.Miss true q1039) (q1309 : Oom.Miss true q856) (q1310 : Oom.Miss true q857) (q1311 : Oom.Miss true q858) (q1312 : Oom.Miss true q472) (q1313 : Oom.Miss true q859) (q1314 : Oom.Miss true q1176)
     (q1315 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q1259) q1175))) => have q1318 := (fun (q1316 : Oom.Miss true q1299) =>
     q1297 q1301 q1302 q1303 q1304 q1305 q1306 q1307 q1308 q1309 q1310 q1311 q1312 q1313 q1316 :); have q1333 := (fun (q1319 : Oom.Holds true q1299) => have q1328 := (Oom.fuse_pos _ _ _ _ _ _ q1327 rfl rfl rfl false _ q1314 q1319 :);
     have q1332 := (Oom.fuse_pos _ _ _ _ _ _ q1331 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1315 q1319 :); (q1300 q1328 q1332 :) :); (Oom.pivot _ _ q1318 q1333 :)
   let q1336 := width (Fin q3 × Fin f.b)
   let q1337 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1336) (Oom.dot (Int.ofNat 1) q1298 Oom.dotZ))
   have q1356 := Oom.fuse_left _ _ _ _ _ _ q1057 q852 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1357 := Oom.fuse_right _ _ _ _ _ _ q1356 q1298 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1358 := Oom.fuse_cancel _ _ _ _ _ _ q1357 (Oom.L q1336) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1359 := Oom.fuse_both _ _ _ _ _ _ q1358 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1363 := fun (q1335 : Oom.Miss false q1337 → False)
     (q1338 : Oom.Miss true q670 → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q765 → Oom.Miss true q1215 → Oom.Miss true q1039 → Oom.Miss true q856 → Oom.Miss true q857 → Oom.Miss true q858 → Oom.Miss true q472 → Oom.Miss true q859 → Oom.Miss true
     (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q1336) q1175)) → False) (q1339 : Oom.Miss true q670) (q1340 : Oom.Miss true q387) (q1341 : Oom.Miss true q547) (q1342 : Oom.Miss true q761) (q1343 : Oom.Miss true q764)
     (q1344 : Oom.Miss true q765) (q1345 : Oom.Miss true q1215) (q1346 : Oom.Miss true q1039) (q1347 : Oom.Miss true q856) (q1348 : Oom.Miss true q857) (q1349 : Oom.Miss true q858) (q1350 : Oom.Miss true q472) (q1351 : Oom.Miss true q859)
     (q1352 : Oom.Miss true q1299) => have q1354 := (fun (q1353 : Oom.Miss false q1337) => q1335 q1353 :); have q1362 := (fun (q1355 : Oom.Holds false q1337) =>
     have q1360 := (Oom.fuse_pos _ _ _ _ _ _ q1359 rfl rfl rfl true _ q1352 q1355 :); (q1338 q1339 q1340 q1341 q1342 q1343 q1344 q1345 q1346 q1347 q1348 q1349 q1350 q1351 q1360 :) :); (Oom.pivot _ _ q1354 q1362 :)
   have q1364 := Oom.Laws.L_leRow _ _ (@Oom.eq_le q1336 _ (@width_prod _ _ _ _ (@instFinitePinFin q3) (@instFinitePinFin _)))
   let q1366 := 1 + q1336
   let q1367 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q1366) q1175)
   have q1387 := Oom.fuse_left _ _ _ _ _ _ q1323 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1388 := Oom.fuse_right _ _ _ _ _ _ q1387 q852 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1389 := Oom.fuse_cancel _ _ _ _ _ _ q1388 (Oom.L q1366) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1390 := Oom.fuse_both _ _ _ _ _ _ q1389 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1392 := Oom.fuse_left _ _ _ _ _ _ q1324 (Oom.L q1336) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1393 := Oom.fuse_cancel _ _ _ _ _ _ q1392 (Oom.L q1366) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1394 := Oom.fuse_both _ _ _ _ _ _ q1393 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1397 := fun (q1365 : Oom.Miss true q670 → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q765 → Oom.Miss true q1215 → Oom.Miss true q1039 → Oom.Miss true q856 → Oom.Miss true q857 → Oom.Miss true q858 → Oom.Miss true q472 → Oom.Miss true q1367 → False)
     (q1368 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1366) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1366)
     (Oom.dot (Int.ofNat 1) (Oom.L q1336) Oom.dotZ))) → False) (q1369 : Oom.Miss true q670) (q1370 : Oom.Miss true q387) (q1371 : Oom.Miss true q547) (q1372 : Oom.Miss true q761) (q1373 : Oom.Miss true q764) (q1374 : Oom.Miss true q765)
     (q1375 : Oom.Miss true q1215) (q1376 : Oom.Miss true q1039) (q1377 : Oom.Miss true q856) (q1378 : Oom.Miss true q857) (q1379 : Oom.Miss true q858) (q1380 : Oom.Miss true q472) (q1381 : Oom.Miss true q859) (q1382 : Oom.Miss true
     (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q1336) q1175))) => have q1385 := (fun (q1383 : Oom.Miss true q1367) => q1365 q1369 q1370 q1371 q1372 q1373 q1374 q1375 q1376 q1377 q1378 q1379 q1380 q1383 :);
     have q1396 := (fun (q1386 : Oom.Holds true q1367) => have q1391 := (Oom.fuse_pos _ _ _ _ _ _ q1390 rfl rfl rfl false _ q1381 q1386 :); have q1395 := (Oom.fuse_pos _ _ _ _ _ _ q1394 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1382 q1386 :); (q1368 q1391 q1395 :) :); (Oom.pivot _ _ q1385 q1396 :)
   let q1399 := Oom.L (Nat.clog 2 q756)
   let q1400 := Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q1399 q1035)
   let q1402 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1399 q669)
   have q1419 := Oom.fuse_left _ _ _ _ _ _ q83 q542 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1420 := Oom.fuse_right _ _ _ _ _ _ q1419 q666 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1421 := Oom.fuse_cancel _ _ _ _ _ _ q1420 q1399 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1422 := Oom.fuse_both _ _ _ _ _ _ q1421 Oom.dotU (Int.ofNat 0) (Int.ofNat 15) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q1426 := fun (q1398 : Oom.Miss false q1400 → False)
     (q1401 : Oom.Miss true q1402 → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q765 → Oom.Miss true q1215 → Oom.Miss true q1039 → Oom.Miss true q856 → Oom.Miss true q857 → Oom.Miss true q858 → Oom.Miss true q472 → Oom.Miss true q1367 → False)
     (q1403 : Oom.Miss true q670) (q1404 : Oom.Miss true q387) (q1405 : Oom.Miss true q547) (q1406 : Oom.Miss true q761) (q1407 : Oom.Miss true q764) (q1408 : Oom.Miss true q765) (q1409 : Oom.Miss true q1215) (q1410 : Oom.Miss true q1039)
     (q1411 : Oom.Miss true q856) (q1412 : Oom.Miss true q857) (q1413 : Oom.Miss true q858) (q1414 : Oom.Miss true q472) (q1415 : Oom.Miss true q1367) => have q1417 := (fun (q1416 : Oom.Miss false q1400) => q1398 q1416 :);
     have q1425 := (fun (q1418 : Oom.Holds false q1400) => have q1423 := (Oom.fuse_pos _ _ _ _ _ _ q1422 rfl rfl rfl true _ q1403 q1418 :); (q1401 q1423 q1404 q1405 q1406 q1407 q1408 q1409 q1410 q1411 q1412 q1413 q1414 q1415 :) :);
     (Oom.pivot _ _ q1417 q1425 :)
   have q1427 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Nat.card_fin q3))
   have q1428 := Oom.fuse_cancel _ _ _ _ _ _ q1201 q1399 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1429 := Oom.fuse_both _ _ _ _ _ _ q1428 Oom.dotU (Int.ofNat 0) (Int.ofNat 15) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
   have q1430 := Oom.fuse_neg _ _ _ _ _ _ q1429 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1206
   have q1431 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1399 q1208))) _ (Oom.Laws.L_leRow _ _ q1427) q1430
   let q1433 := Oom.L (Nat.clog 2 q948)
   let q1434 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1433 q607)
   let q1436 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1433 q669)
   have q1453 := Oom.fuse_cancel _ _ _ _ _ _ q657 q1433 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1454 := Oom.fuse_both _ _ _ _ _ _ q1453 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1458 := fun (q1432 : Oom.Miss false q1434 → False)
     (q1435 : Oom.Miss true q1402 → Oom.Miss true q1436 → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q765 → Oom.Miss true q1215 → Oom.Miss true q1039 → Oom.Miss true q856 → Oom.Miss true q857 → Oom.Miss true q858 → Oom.Miss true q472 → Oom.Miss true q1367 → False)
     (q1437 : Oom.Miss true q1402) (q1438 : Oom.Miss true q387) (q1439 : Oom.Miss true q547) (q1440 : Oom.Miss true q761) (q1441 : Oom.Miss true q764) (q1442 : Oom.Miss true q765) (q1443 : Oom.Miss true q1215) (q1444 : Oom.Miss true q1039)
     (q1445 : Oom.Miss true q856) (q1446 : Oom.Miss true q857) (q1447 : Oom.Miss true q858) (q1448 : Oom.Miss true q472) (q1449 : Oom.Miss true q1367) => have q1451 := (fun (q1450 : Oom.Miss false q1434) => q1432 q1450 :);
     have q1457 := (fun (q1452 : Oom.Holds false q1434) => have q1455 := (Oom.fuse_pos _ _ _ _ _ _ q1454 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1452 :);
     (q1435 q1437 q1455 q1438 q1439 q1440 q1441 q1442 q1443 q1444 q1445 q1446 q1447 q1448 q1449 :) :); (Oom.pivot _ _ q1451 q1457 :)
   have q1459 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Nat.card_fin f.b))
   have q1460 := Oom.fuse_cancel _ _ _ _ _ _ q1288 q1433 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1461 := Oom.fuse_both _ _ _ _ _ _ q1460 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1462 := Oom.fuse_neg _ _ _ _ _ _ q1461 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1293
   have q1463 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1433 q1295))) _ (Oom.Laws.L_leRow _ _ q1459) q1462
   let q1465 := Oom.L (Nat.clog 2 q756 + Nat.clog 2 q948)
   let q1467 := Oom.dot (Int.ofNat 1) q1465 q760
   let q1468 := Oom.dot (Int.ofNat 9) Oom.dotU q1467
   let q1484 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1465 q607)
   have q1489 := Oom.fuse_cancel _ _ _ _ _ _ q1233 q1465 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1490 := Oom.fuse_both _ _ _ _ _ _ q1489 Oom.dotU (Int.ofNat 9) (Int.ofNat 1) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
   have q1492 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 8)
   have q1493 := Oom.fuse_left _ _ _ _ _ _ q1492 q54 (Int.ofNat 20000) (Int.ofNat 2500) rfl
   have q1494 := Oom.fuse_left _ _ _ _ _ _ q1493 q107 (Int.negSucc 19999) (Int.negSucc 2499) rfl
   have q1495 := Oom.fuse_left _ _ _ _ _ _ q1494 q160 (Int.negSucc 103) (Int.negSucc 12) rfl
   have q1496 := Oom.fuse_cancel _ _ _ _ _ _ q1495 q542 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1497 := Oom.fuse_cancel _ _ _ _ _ _ q1496 q1465 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1498 := Oom.fuse_both _ _ _ _ _ _ q1497 Oom.dotU (Int.ofNat 15) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q1502 := fun (q1464 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1465 (Oom.dot (Int.ofNat 1) q1399 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1465 (Oom.dot
     (Int.ofNat 1) q1433 Oom.dotZ))) → False) (q1466 : Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q1468 → Oom.Miss true q1215 → Oom.Miss true q1039 → Oom.Miss true q856 → Oom.Miss true
     (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1465 q1175)) → Oom.Miss true q858 → Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.ofNat 1) q1465 q550)) → Oom.Miss true q1367 → False) (q1469 : Oom.Miss true q1402)
     (q1470 : Oom.Miss true q1436) (q1471 : Oom.Miss true q387) (q1472 : Oom.Miss true q547) (q1473 : Oom.Miss true q761) (q1474 : Oom.Miss true q764) (q1475 : Oom.Miss true q765) (q1476 : Oom.Miss true q1215) (q1477 : Oom.Miss true q1039)
     (q1478 : Oom.Miss true q856) (q1479 : Oom.Miss true q857) (q1480 : Oom.Miss true q858) (q1481 : Oom.Miss true q472) (q1482 : Oom.Miss true q1367) => have q1487 := (fun (q1483 : Oom.Miss false q1484) => have q1485 := (Oom.fuse_neg
     (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1465 (Oom.dot (Int.ofNat 1) q1399 Oom.dotZ))) q1484 q1402 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q607 _
     (@Oom.fuse_left _ _ _ _ q607 q669 q653 q1399 _ _ (@Eq.refl ℤ (Int.ofNat 1))) q1465 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) rfl rfl rfl false false q1469 q1483 :); have q1486 := (Oom.fuse_neg (Int.ofNat 1)
     (Int.negSucc 0) (Int.ofNat 1) (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1465 (Oom.dot (Int.ofNat 1) q1433 Oom.dotZ))) q1484 q1436 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q607 _
     (@Oom.fuse_left _ _ _ _ q607 q669 q653 q1433 _ _ (@Eq.refl ℤ (Int.ofNat 1))) q1465 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) rfl rfl rfl false false q1470 q1483 :); (q1464 q1485 q1486 :) :); have q1501 := (fun
     (q1488 : Oom.Holds false q1484) => have q1491 := (Oom.fuse_pos _ _ _ _ _ _ q1490 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1475 q1488 :);
     have q1499 := (Oom.fuse_pos _ _ _ _ _ _ q1498 rfl rfl rfl true _ q1481 q1488 :); (q1466 q1471 q1472 q1473 q1474 q1491 q1476 q1477 q1478 (@Oom.fuse_pos _ _ _ _ q1484 q857 (@Oom.fuse_both _ _ _ _ _ _
     (@Oom.fuse_cancel _ _ _ q1175 q607 _ q1279 q1465 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1479 q1488) q1480 q1499 q1482 :) :); (Oom.pivot _ _ q1487 q1501 :)
   have q1503 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 q756 + Nat.clog 2 q948))
   let q1505 := Oom.L q16
   let q1506 := Oom.dot (Int.ofNat 1) q1465 Oom.dotZ
   let q1507 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1505 q1506)
   let q1509 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1505 q1175)
   let q1510 := Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.ofNat 1) q1505 q550)
   have q1526 := Oom.fuse_right _ _ _ _ _ _ q1356 q1465 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1527 := Oom.fuse_cancel _ _ _ _ _ _ q1526 q1505 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1528 := Oom.fuse_both _ _ _ _ _ _ q1527 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q1530 := Oom.fuse_right _ _ _ _ _ _ q747 q1465 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1531 := Oom.fuse_cancel _ _ _ _ _ _ q1530 q1505 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1532 := Oom.fuse_both _ _ _ _ _ _ q1531 Oom.dotU (Int.ofNat 15) (Int.ofNat 0) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q1536 := fun (q1504 : Oom.Miss false q1507 → False)
     (q1508 : Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q1468 → Oom.Miss true q1215 → Oom.Miss true q1039 → Oom.Miss true q856 → Oom.Miss true q1509 → Oom.Miss true q858 → Oom.Miss true q1510 → Oom.Miss true q1367 → False)
     (q1511 : Oom.Miss true q387) (q1512 : Oom.Miss true q547) (q1513 : Oom.Miss true q761) (q1514 : Oom.Miss true q764) (q1515 : Oom.Miss true q1468) (q1516 : Oom.Miss true q1215) (q1517 : Oom.Miss true q1039) (q1518 : Oom.Miss true q856)
     (q1519 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1465 q1175))) (q1520 : Oom.Miss true q858) (q1521 : Oom.Miss true (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.ofNat 1) q1465 q550)))
     (q1522 : Oom.Miss true q1367) => have q1524 := (fun (q1523 : Oom.Miss false q1507) => q1504 q1523 :); have q1535 := (fun (q1525 : Oom.Holds false q1507) => have q1529 := (Oom.fuse_pos _ _ _ _ _ _ q1528 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1519 q1525 :); have q1533 := (Oom.fuse_pos _ _ _ _ _ _ q1532 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1521 q1525 :);
     (q1508 q1511 q1512 q1513 q1514 q1515 q1516 q1517 q1518 q1529 q1520 q1533 q1522 :) :); (Oom.pivot _ _ q1524 q1535 :)
   have q1537 := Oom.Laws.L_leRow _ _ (@Oom.Push.cLog q14 _ (@Oom.eq_le q14 _ (@Nat.card_prod _ _)))
   have q1538 := Oom.fuse_right _ _ _ _ _ _ q74 q1465 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1539 := Oom.fuse_left _ _ _ _ _ _ q1538 (Oom.L (Nat.clog 2 (q756 * q948))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1540 := Oom.fuse_cancel _ _ _ _ _ _ q1539 q1505 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1541 := Oom.fuse_both _ _ _ _ _ _ q1540 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1542 := Oom.fuse_cancel _ _ _ _ _ _ q83 q1465 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1543 := Oom.fuse_cancel _ _ _ _ _ _ q1542 (Oom.L (Nat.clog 2 (q756 * q948))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1544 := Oom.fuse_both _ _ _ _ _ _ q1543 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1545 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (q756 * q948))) q1506)) (@Oom.Laws.L_leRow _ _ (@Oom.C.mul q756 q948))
   have q1546 := Oom.fuse_pos _ _ _ _ _ _ q1544 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1545
   have q1547 := Oom.fuse_neg _ _ _ _ _ _ q1541 rfl rfl rfl false false q1546
   have q1548 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1505 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (q756 * q948))) Oom.dotZ)))) _ q1537 q1547
   let q1550 := q1366 + q16
   let q1551 := Oom.L q1550
   let q1552 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1551 q1175)
   have q1570 := Oom.fuse_left _ _ _ _ _ _ q1324 (Oom.L q1366) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1571 := Oom.fuse_cancel _ _ _ _ _ _ q1570 q1551 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1572 := Oom.fuse_both _ _ _ _ _ _ q1571 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1574 := Oom.fuse_left _ _ _ _ _ _ q1324 q1505 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1575 := Oom.fuse_cancel _ _ _ _ _ _ q1574 q1551 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1576 := Oom.fuse_both _ _ _ _ _ _ q1575 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1580 := fun (q1549 : Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q1468 → Oom.Miss true q1215 → Oom.Miss true q1039 → Oom.Miss true q856 → Oom.Miss true q1509 → Oom.Miss true q858 → Oom.Miss true q1510 → Oom.Miss true q1552 → False)
     (q1553 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1551 (Oom.dot (Int.ofNat 1) (Oom.L q1366) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1551 (Oom.dot
     (Int.ofNat 1) q1505 Oom.dotZ))) → False) (q1554 : Oom.Miss true q387) (q1555 : Oom.Miss true q547) (q1556 : Oom.Miss true q761) (q1557 : Oom.Miss true q764) (q1558 : Oom.Miss true q1468) (q1559 : Oom.Miss true q1215)
     (q1560 : Oom.Miss true q1039) (q1561 : Oom.Miss true q856) (q1562 : Oom.Miss true q1509) (q1563 : Oom.Miss true q858) (q1564 : Oom.Miss true q1510) (q1565 : Oom.Miss true q1367) => have q1568 := (fun (q1566 : Oom.Miss true q1552) =>
     q1549 q1554 q1555 q1556 q1557 q1558 q1559 q1560 q1561 q1562 q1563 q1564 q1566 :); have q1577 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 5) (Oom.dot (Int.ofNat 1) q1505 q1175) rfl q1562 :); have q1579 := (fun
     (q1569 : Oom.Holds true q1552) => have q1573 := (Oom.fuse_pos _ _ _ _ _ _ q1572 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1565 q1569 :); have q1578 := (Oom.fuse_pos _ _ _ _ _ _ q1576 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1577 q1569 :); (q1553 q1573 q1578 :) :); (Oom.pivot _ _ q1568 q1579 :)
   let q1582 := Oom.L (q851 * q1550)
   let q1583 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1582 q546)
   let q1585 := Oom.dot (Int.ofNat 1) q852 Oom.dotZ
   have q1602 := Oom.fuse_left _ _ _ _ _ _ q1323 q852 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1603 := Oom.fuse_left _ _ _ _ _ _ q1602 q1551 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1604 := Oom.fuse_cancel _ _ _ _ _ _ q1603 q1582 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1605 := Oom.fuse_both _ _ _ _ _ _ q1604 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1608 := Oom.fuse_cancel _ _ _ _ _ _ q1323 q1582 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1609 := Oom.fuse_both _ _ _ _ _ _ q1608 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1612 := fun (q1581 : Oom.Miss true q1583 → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q1468 → Oom.Miss true q1215 → Oom.Miss true q1039 → Oom.Miss true q856 → Oom.Miss true q1509 → Oom.Miss true q858 → Oom.Miss true q1510 → False)
     (q1584 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1582 (Oom.dot (Int.ofNat 1) q1551 q1585))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1582 Oom.dotZ)) → False)
     (q1586 : Oom.Miss true q387) (q1587 : Oom.Miss true q547) (q1588 : Oom.Miss true q761) (q1589 : Oom.Miss true q764) (q1590 : Oom.Miss true q1468) (q1591 : Oom.Miss true q1215) (q1592 : Oom.Miss true q1039) (q1593 : Oom.Miss true q856)
     (q1594 : Oom.Miss true q1509) (q1595 : Oom.Miss true q858) (q1596 : Oom.Miss true q1510) (q1597 : Oom.Miss true q1552) => have q1600 := (fun (q1598 : Oom.Miss true q1583) =>
     q1581 q1598 q1586 q1587 q1588 q1589 q1590 q1591 q1592 q1593 q1594 q1595 q1596 :); have q1607 := (Oom.weaken true true (Int.ofNat 0) (Int.ofNat 3) q546 rfl q1587 :); have q1611 := (fun (q1601 : Oom.Holds true q1583) =>
     have q1606 := (Oom.fuse_pos _ _ _ _ _ _ q1605 rfl rfl rfl false _ q1597 q1601 :); have q1610 := (Oom.fuse_pos _ _ _ _ _ _ q1609 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1607 q1601 :);
     (q1584 q1606 q1610 :) :); (Oom.pivot _ _ q1600 q1611 :)
   let q1614 := Oom.L q5
   let q1615 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1614 (Oom.dot (Int.ofNat 1) q1582 Oom.dotZ))
   let q1617 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1614 q546)
   have q1633 := Oom.fuse_right _ _ _ _ _ _ q1057 q1582 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1634 := Oom.fuse_cancel _ _ _ _ _ _ q1633 q1614 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1635 := Oom.fuse_both _ _ _ _ _ _ q1634 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1639 := fun (q1613 : Oom.Miss false q1615 → False)
     (q1616 : Oom.Miss true q1617 → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q1468 → Oom.Miss true q1215 → Oom.Miss true q1039 → Oom.Miss true q856 → Oom.Miss true q1509 → Oom.Miss true q858 → Oom.Miss true q1510 → False)
     (q1618 : Oom.Miss true q1583) (q1619 : Oom.Miss true q387) (q1620 : Oom.Miss true q547) (q1621 : Oom.Miss true q761) (q1622 : Oom.Miss true q764) (q1623 : Oom.Miss true q1468) (q1624 : Oom.Miss true q1215) (q1625 : Oom.Miss true q1039)
     (q1626 : Oom.Miss true q856) (q1627 : Oom.Miss true q1509) (q1628 : Oom.Miss true q858) (q1629 : Oom.Miss true q1510) => have q1631 := (fun (q1630 : Oom.Miss false q1615) => q1613 q1630 :); have q1638 := (fun
     (q1632 : Oom.Holds false q1615) => have q1636 := (Oom.fuse_pos _ _ _ _ _ _ q1635 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1618 q1632 :);
     (q1616 q1636 q1619 q1620 q1621 q1622 q1623 q1624 q1625 q1626 q1627 q1628 q1629 :) :); (Oom.pivot _ _ q1631 q1638 :)
   have q1640 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
   have q1641 := Oom.fuse_right _ _ _ _ _ _ q74 q1582 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1642 := Oom.fuse_left _ _ _ _ _ _ q1641 (Oom.L q4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1643 := Oom.fuse_cancel _ _ _ _ _ _ q1642 q1614 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1644 := Oom.fuse_both _ _ _ _ _ _ q1643 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1645 := Oom.fuse_cancel _ _ _ _ _ _ q83 q1582 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1646 := Oom.fuse_cancel _ _ _ _ _ _ q1645 (Oom.L q4) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1647 := Oom.fuse_both _ _ _ _ _ _ q1646 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1648 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q4) (Oom.dot (Int.ofNat 1) q1582 Oom.dotZ))) (@Oom.Laws.L_leRow q4 _ (@Oom.eq_le q4 _ rfl))
   have q1649 := Oom.fuse_pos _ _ _ _ _ _ q1647 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1648
   have q1650 := Oom.fuse_neg _ _ _ _ _ _ q1644 rfl rfl rfl false false q1649
   have q1651 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
   have q1652 := Oom.fuse_left _ _ _ _ _ _ q74 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1653 := Oom.fuse_cancel _ _ _ _ _ _ q1652 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1654 := Oom.fuse_both _ _ _ _ _ _ q1653 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1655 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1656 := Oom.fuse_both _ _ _ _ _ _ q1655 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1657 := Oom.fuse_pos _ _ _ _ _ _ q1656 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q1658 := Oom.fuse_neg _ _ _ _ _ _ q1654 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1657
   have q1659 := Oom.fuse_both _ _ _ _ _ _ q1655 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1660 := Oom.fuse_pos _ _ _ _ _ _ q1659 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q1661 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q1660
   have q1662 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q1651) q1658 q1661
   have q1663 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1664 := Oom.fuse_both _ _ _ _ _ _ q1663 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1665 := Oom.fuse_pos _ _ _ _ _ _ q1664 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1662)
   have q1666 := Oom.FM.Forward.constImp (Oom.Miss false q1615) _ q1665
   have q1667 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1614 (Oom.dot (Int.ofNat 1) (Oom.L q4) Oom.dotZ)))) _ _ (And.right q1640) q1650 q1666
   let q1669 := Oom.L q15
   let q1670 := Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q1669 q853)
   have q1687 := Oom.fuse_left _ _ _ _ _ _ q886 q1505 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1688 := Oom.fuse_cancel _ _ _ _ _ _ q1687 q1669 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1689 := Oom.fuse_both _ _ _ _ _ _ q1688 Oom.dotU (Int.ofNat 3) (Int.ofNat 12) (Int.ofNat 15) (@Eq.refl ℤ (Int.ofNat 15))
   have q1693 := fun (q1668 : Oom.Miss false q1670 → False)
     (q1671 : Oom.Miss true q1617 → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q1468 → Oom.Miss true q1215 → Oom.Miss true q1039 → Oom.Miss true q856 → Oom.Miss true q1509 → Oom.Miss true
     (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1669 q762)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1669 (Oom.dot (Int.ofNat 1) q1505 q546))) → False) (q1672 : Oom.Miss true q1617)
     (q1673 : Oom.Miss true q387) (q1674 : Oom.Miss true q547) (q1675 : Oom.Miss true q761) (q1676 : Oom.Miss true q764) (q1677 : Oom.Miss true q1468) (q1678 : Oom.Miss true q1215) (q1679 : Oom.Miss true q1039) (q1680 : Oom.Miss true q856)
     (q1681 : Oom.Miss true q1509) (q1682 : Oom.Miss true q858) (q1683 : Oom.Miss true q1510) => have q1685 := (fun (q1684 : Oom.Miss false q1670) => q1668 q1684 :); have q1692 := (fun (q1686 : Oom.Holds false q1670) =>
     have q1690 := (Oom.fuse_pos _ _ _ _ _ _ q1689 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1683 q1686 :); (q1671 q1672 q1673 q1674 q1675 q1676 q1677 q1678 q1679 q1680 q1681 (@Oom.fuse_pos _ _ _ _ q1670 q858
     (@Oom.fuse_both _ _ _ _ _ q724 (@Oom.fuse_cancel _ _ _ q762 q853 q724 q887 q1669 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 15))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q1682 q1686) q1690 :) :); (Oom.pivot _ _ q1685 q1692 :)
   have q1694 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q15))
   have q1695 := Oom.fuse_left _ _ _ _ _ _ q938 q1007 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1696 := Oom.fuse_cancel _ _ _ _ _ _ q1695 (Oom.L 4096) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1697 := Oom.fuse_both _ _ _ _ _ _ q1696 Oom.dotU (Int.negSucc 11) (Int.ofNat 12) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1698 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 4096) 12 (@Eq.refl Bool true)
   have q1699 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4096) Oom.dotZ)) q1698
   have q1700 := Oom.fuse_pos _ _ _ _ _ _ q1697 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1015 q1699
   have q1701 := Oom.fuse_left _ _ _ _ _ _ q1016 (Oom.L 4096) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1702 := Oom.fuse_cancel _ _ _ _ _ _ q1701 q1669 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1703 := Oom.fuse_both _ _ _ _ _ _ q1702 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
   have q1704 := Oom.fuse_neg _ _ _ _ _ _ q1703 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1700
   have q1705 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20000000000000000000000000000000000000013)
   have q1706 := Oom.fuse_cancel _ _ _ _ _ _ q1705 (Oom.V q38) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1707 := Oom.fuse_both _ _ _ _ _ _ q1706 Oom.dotU (Int.negSucc 20000000000000000000000000000000000000012) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1708 := Oom.fuse_pos _ _ _ _ _ _ q1707 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor q38))
   have q1709 := Oom.fuse_both _ _ _ _ _ _ q931 Oom.dotU (Int.negSucc 12) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 20000000000000000000000000000000000000012) rfl
   have q1710 := Oom.fuse_pos _ _ _ _ _ _ q1709 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1708 q829
   have q1711 := Oom.fuse_cancel _ _ _ _ _ _ q905 q1669 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1712 := Oom.fuse_both _ _ _ _ _ _ q1711 Oom.dotU (Int.negSucc 0) (Int.ofNat 12) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
   have q1713 := Oom.fuse_neg _ _ _ _ _ _ q1712 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1710
   have q1714 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1669 (Oom.dot (Int.ofNat 1) (Oom.L 4096) q1020)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1669 Oom.dotZ))) _ q1694 q1704 q1713
   let q1716 := Oom.L q17
   let q1717 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1716 (Oom.dot (Int.ofNat 1) q1669 q546))
   have q1735 := Oom.fuse_right _ _ _ _ _ _ q1387 q1669 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1736 := Oom.fuse_cancel _ _ _ _ _ _ q1735 q1716 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1737 := Oom.fuse_both _ _ _ _ _ _ q1736 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1739 := Oom.fuse_left _ _ _ _ _ _ q1323 q1505 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1740 := Oom.fuse_right _ _ _ _ _ _ q1739 q1669 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1741 := Oom.fuse_cancel _ _ _ _ _ _ q1740 q1716 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1742 := Oom.fuse_both _ _ _ _ _ _ q1741 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1745 := fun (q1715 : Oom.Miss true q1617 → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q1468 → Oom.Miss true q1215 → Oom.Miss true q1039 → Oom.Miss true q856 → Oom.Miss true q1509 → Oom.Miss true q1717 → False)
     (q1718 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1716 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1716 (Oom.dot
     (Int.ofNat 1) q1505 Oom.dotZ))) → False) (q1719 : Oom.Miss true q1617) (q1720 : Oom.Miss true q387) (q1721 : Oom.Miss true q547) (q1722 : Oom.Miss true q761) (q1723 : Oom.Miss true q764) (q1724 : Oom.Miss true q1468)
     (q1725 : Oom.Miss true q1215) (q1726 : Oom.Miss true q1039) (q1727 : Oom.Miss true q856) (q1728 : Oom.Miss true q1509) (q1729 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1669 q762))) (q1730 : Oom.Miss true
     (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1669 (Oom.dot (Int.ofNat 1) q1505 q546)))) => have q1733 := (fun (q1731 : Oom.Miss true q1717) => q1715 q1719 q1720 q1721 q1722 q1723 q1724 q1725 q1726 q1727 q1728 q1731 :);
     have q1744 := (fun (q1734 : Oom.Holds true q1717) => have q1738 := (Oom.fuse_pos _ _ _ _ _ _ q1737 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1729 q1734 :);
     have q1743 := (Oom.fuse_pos _ _ _ _ _ _ q1742 rfl rfl rfl false _ q1730 q1734 :); (q1718 q1738 q1743 :) :); (Oom.pivot _ _ q1733 q1744 :)
   let q1747 := Oom.L q18
   let q1748 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1747 q546)
   have q1765 := Oom.fuse_left _ _ _ _ _ _ q1323 q1669 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1766 := Oom.fuse_left _ _ _ _ _ _ q1765 q1716 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1767 := Oom.fuse_cancel _ _ _ _ _ _ q1766 q1747 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1768 := Oom.fuse_both _ _ _ _ _ _ q1767 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1771 := Oom.fuse_cancel _ _ _ _ _ _ q1323 q1747 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1772 := Oom.fuse_both _ _ _ _ _ _ q1771 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) rfl
   have q1775 := fun (q1746 : Oom.Miss true q1617 → Oom.Miss true q1748 → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q1468 → Oom.Miss true q1215 → Oom.Miss true q1039 → Oom.Miss true q856 → Oom.Miss true q1509 → False)
     (q1749 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1747 (Oom.dot (Int.ofNat 1) q1716 (Oom.dot (Int.ofNat 1) q1669 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1747 Oom.dotZ)) → False) (q1750 : Oom.Miss true q1617) (q1751 : Oom.Miss true q387) (q1752 : Oom.Miss true q547) (q1753 : Oom.Miss true q761) (q1754 : Oom.Miss true q764) (q1755 : Oom.Miss true q1468)
     (q1756 : Oom.Miss true q1215) (q1757 : Oom.Miss true q1039) (q1758 : Oom.Miss true q856) (q1759 : Oom.Miss true q1509) (q1760 : Oom.Miss true q1717) => have q1763 := (fun (q1761 : Oom.Miss true q1748) =>
     q1746 q1750 q1761 q1751 q1752 q1753 q1754 q1755 q1756 q1757 q1758 q1759 :); have q1770 := (Oom.weaken true true (Int.ofNat 1) (Int.ofNat 3) q546 rfl q1752 :); have q1774 := (fun (q1764 : Oom.Holds true q1748) =>
     have q1769 := (Oom.fuse_pos _ _ _ _ _ _ q1768 rfl rfl rfl false _ q1760 q1764 :); have q1773 := (Oom.fuse_pos _ _ _ _ _ _ q1772 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1770 q1764 :);
     (q1749 q1769 q1773 :) :); (Oom.pivot _ _ q1763 q1774 :)
   let q1777 := Oom.L q19
   let q1778 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1777 (Oom.dot (Int.ofNat 1) q1747 Oom.dotZ))
   let q1780 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1777 q546)
   have q1795 := Oom.fuse_right _ _ _ _ _ _ q1057 q1747 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1796 := Oom.fuse_cancel _ _ _ _ _ _ q1795 q1777 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1797 := Oom.fuse_both _ _ _ _ _ _ q1796 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1801 := fun (q1776 : Oom.Miss false q1778 → False)
     (q1779 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q1468 → Oom.Miss true q1215 → Oom.Miss true q1039 → Oom.Miss true q856 → Oom.Miss true q1509 → False)
     (q1781 : Oom.Miss true q1617) (q1782 : Oom.Miss true q1748) (q1783 : Oom.Miss true q387) (q1784 : Oom.Miss true q547) (q1785 : Oom.Miss true q761) (q1786 : Oom.Miss true q764) (q1787 : Oom.Miss true q1468) (q1788 : Oom.Miss true q1215)
     (q1789 : Oom.Miss true q1039) (q1790 : Oom.Miss true q856) (q1791 : Oom.Miss true q1509) => have q1793 := (fun (q1792 : Oom.Miss false q1778) => q1776 q1792 :); have q1800 := (fun (q1794 : Oom.Holds false q1778) =>
     have q1798 := (Oom.fuse_pos _ _ _ _ _ _ q1797 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1782 q1794 :); (q1779 q1781 q1798 q1783 q1784 q1785 q1786 q1787 q1788 q1789 q1790 q1791 :) :);
     (Oom.pivot _ _ q1793 q1800 :)
   have q1802 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q19))
   have q1803 := Oom.FM.Forward.lift2 (Oom.Miss false q1778) _ _ (And.right q1802) (@Oom.FM.Forward.trivialImp _) (@Oom.FM.Forward.constImp _ _ q1660)
   let q1805 := width (Fin f.w → Bool)
   let q1806 := Oom.L (1 + q1805)
   let q1807 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1806 (Oom.dot (Int.ofNat 1) q542 (Oom.dot (Int.ofNat 104) q160 Oom.dotZ)))
   have q1823 := Oom.fuse_cancel _ _ _ _ _ _ q570 q160 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1824 := Oom.fuse_cancel _ _ _ _ _ _ q1823 q542 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1825 := Oom.fuse_left _ _ _ _ _ _ q1824 q852 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1826 := Oom.fuse_cancel _ _ _ _ _ _ q1825 q1806 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1827 := Oom.fuse_both _ _ _ _ _ _ q1826 Oom.dotU (Int.ofNat 5) (Int.ofNat 1) (Int.ofNat 6) rfl
   have q1831 := fun (q1804 : Oom.Miss false q1807 → False)
     (q1808 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q1468 → Oom.Miss true q1215 → Oom.Miss true q1039 → Oom.Miss true (Oom.dot
     (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1806 q1175)) → Oom.Miss true q1509 → False) (q1809 : Oom.Miss true q1617) (q1810 : Oom.Miss true q1780) (q1811 : Oom.Miss true q387) (q1812 : Oom.Miss true q547)
     (q1813 : Oom.Miss true q761) (q1814 : Oom.Miss true q764) (q1815 : Oom.Miss true q1468) (q1816 : Oom.Miss true q1215) (q1817 : Oom.Miss true q1039) (q1818 : Oom.Miss true q856) (q1819 : Oom.Miss true q1509) => have q1821 := (fun
     (q1820 : Oom.Miss false q1807) => q1804 q1820 :); have q1830 := (fun (q1822 : Oom.Holds false q1807) => have q1828 := (Oom.fuse_pos _ _ _ _ _ _ q1827 rfl rfl rfl true _ q1818 q1822 :);
     (q1808 q1809 q1810 q1811 q1812 q1813 q1814 q1815 q1816 q1817 q1828 q1819 :) :); (Oom.pivot _ _ q1821 q1830 :)
   have q1832 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + q1805)))
   have q1833 := Oom.fuse_right _ _ _ _ _ _ q74 q160 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q1834 := Oom.fuse_right _ _ _ _ _ _ q1833 q542 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1835 := Oom.fuse_left _ _ _ _ _ _ q1834 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1836 := Oom.fuse_cancel _ _ _ _ _ _ q1835 q1806 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1837 := Oom.fuse_both _ _ _ _ _ _ q1836 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1838 := Oom.fuse_left _ _ _ _ _ _ q83 q160 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1839 := Oom.fuse_left _ _ _ _ _ _ q1838 q542 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1840 := Oom.fuse_cancel _ _ _ _ _ _ q1839 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1841 := Oom.fuse_both _ _ _ _ _ _ q1840 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1842 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104)
   have q1843 := Oom.fuse_left _ _ _ _ _ _ q1842 q160 (Int.negSucc 103) (Int.negSucc 0) rfl
   have q1844 := Oom.fuse_cancel _ _ _ _ _ _ q1843 q542 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1845 := Oom.fuse_both _ _ _ _ _ _ q1844 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1846 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
   have q1847 := Oom.fuse_right _ _ _ _ _ _ q1846 q107 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q1848 := Oom.fuse_cancel _ _ _ _ _ _ q1847 q160 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1849 := Oom.fuse_both _ _ _ _ _ _ q1848 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1850 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000)
   have q1851 := Oom.fuse_right _ _ _ _ _ _ q1850 q54 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
   have q1852 := Oom.fuse_cancel _ _ _ _ _ _ q1851 q107 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1853 := Oom.fuse_both _ _ _ _ _ _ q1852 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1854 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q126 q158)
   have q1855 := Oom.fuse_pos _ _ _ _ _ _ q1853 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ q56 _ (@Oom.fuse_both _ _ _ _ q55 _ (@Oom.fuse_cancel _ _ _ _ _ _ q1850 q54 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q829) q1854
   have q1856 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q178 q188)
   have q1857 := Oom.fuse_pos _ _ _ _ _ _ q1849 rfl rfl rfl true _ q1855 q1856
   have q1858 := Oom.fuse_pos _ _ _ _ _ _ q1845 rfl rfl rfl true _ q1857 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor _))
   have q1859 := Oom.fuse_pos _ _ _ _ _ _ q1841 rfl rfl rfl true _ q1858 q941
   have q1860 := Oom.fuse_neg _ _ _ _ _ _ q1837 rfl rfl rfl false false q1859
   have q1861 := Oom.fuse_cancel _ _ _ _ _ _ q83 q160 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1862 := Oom.fuse_cancel _ _ _ _ _ _ q1861 q542 (Int.negSucc 0) (Int.ofNat 1) rfl
   let q1863 := Oom.L q1805
   have q1864 := Oom.fuse_cancel _ _ _ _ _ _ q1862 q1863 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1865 := Oom.fuse_both _ _ _ _ _ _ q1864 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1867 := @width_pi _ _ _ (@Finite.of_fintype (Fin f.w) (Fin.fintype f.w)) (fun (q1866 : Fin f.w) => instFinitePinBool)
   have q1868 := @Finite.of_fintype (Fin f.w) (Fin.fintype f.w)
   have q1869 := @Eq.refl ℕ (@Finset.sum (Fin f.w) ℕ _ (@Finset.univ (Fin f.w) (Fintype.ofFinite (Fin f.w))) (fun i => width Bool))
   have q1870 := Oom.eq_le (tally fun (i : Fin f.w) => width Bool) _ q1869
   let q1872 := Oom.L (Nat.card (Fin f.w) * peak fun (i : Fin f.w) => width Bool)
   let q1873 := Oom.L (peak fun (i : Fin f.w) => width Bool)
   have q1876 := fun (q1871 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1872 (Oom.dot (Int.ofNat 1) q1873 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Fin f.w))) Oom.dotZ))))) (q1874 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1872 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1872 _ _ _ (@Oom.Order.step _ _ _ q1873 _ _ rfl) rfl) q1871) q1874
   have q1877 := Oom.fuse_left _ _ _ _ _ _ q1834 (Oom.L (Nat.card (Fin f.w))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1878 := Oom.fuse_left _ _ _ _ _ _ q1877 q1873 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1879 := Oom.fuse_cancel _ _ _ _ _ _ q1878 q1872 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1880 := Oom.fuse_both _ _ _ _ _ _ q1879 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1881 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin f.w))
   let q1883 := Oom.L (f.d * c.s ^ shield 104)
   let q1884 := Oom.L (c.s ^ shield 104)
   let q1886 := Oom.dot (Int.negSucc 0) q1883 Oom.dotZ
   have q1888 := fun (q1882 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1883 (Oom.dot (Int.ofNat 1) q1884 (Oom.dot (Int.ofNat 1) q635 Oom.dotZ))))) (q1885 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU q1886)) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1883 _ _ _ (@Oom.Order.step _ _ q635 q1884 _ _ rfl) rfl) q1882) q1885
   have q1889 := Oom.fuse_left _ _ _ _ _ _ q1834 q635 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1890 := Oom.fuse_left _ _ _ _ _ _ q1889 q1884 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1891 := Oom.fuse_cancel _ _ _ _ _ _ q1890 q1883 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1892 := Oom.fuse_both _ _ _ _ _ _ q1891 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1893 := Oom.fuse_left _ _ _ _ _ _ q1861 q542 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1894 := Oom.fuse_left _ _ _ _ _ _ q1893 q635 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1895 := Oom.fuse_cancel _ _ _ _ _ _ q1894 q1884 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1896 := Oom.fuse_both _ _ _ _ _ _ q1895 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1897 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ shield 104 :)) _ (shield_eq 104) (@Eq.refl Bool true)
   have q1898 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 104)
   have q1899 := Oom.fuse_right _ _ _ _ _ _ q1898 q160 (Int.ofNat 104) (Int.negSucc 0) rfl
   have q1900 := Oom.fuse_left _ _ _ _ _ _ q1899 q604 (Int.ofNat 104) (Int.ofNat 1) rfl
   have q1901 := Oom.fuse_cancel _ _ _ _ _ _ q1900 q1884 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1902 := Oom.fuse_both _ _ _ _ _ _ q1901 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1903 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
   have q1904 := Oom.fuse_right _ _ _ _ _ _ q74 q160 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1905 := Oom.fuse_left _ _ _ _ _ _ q1904 q620 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1906 := Oom.fuse_cancel _ _ _ _ _ _ q1905 q604 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1907 := Oom.fuse_both _ _ _ _ _ _ q1906 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1908 := Oom.fuse_cancel _ _ _ _ _ _ q83 q160 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1909 := Oom.fuse_cancel _ _ _ _ _ _ q1908 q620 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1910 := Oom.fuse_both _ _ _ _ _ _ q1909 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1911 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
   have q1912 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q620 (Oom.dot (Int.ofNat 1) q160 Oom.dotZ))) q1911
   have q1913 := Oom.fuse_pos _ _ _ _ _ _ q1910 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1912
   have q1914 := Oom.fuse_neg _ _ _ _ _ _ q1907 rfl rfl rfl false false q1913
   have q1915 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q604 (Oom.dot (Int.ofNat 1) q620 Oom.dotZ)))) _ q1903 q1914
   have q1916 := Oom.fuse_cancel _ _ _ _ _ _ q1908 q604 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1917 := Oom.fuse_both _ _ _ _ _ _ q1916 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1918 := Oom.fuse_pos _ _ _ _ _ _ q1917 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1915)
   have q1919 := Oom.fuse_neg _ _ _ _ _ _ q1902 rfl rfl rfl false false q1918
   have q1920 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000) (Int.ofNat 1)
   have q1921 := Oom.fuse_right _ _ _ _ _ _ q1920 q54 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
   have q1922 := Oom.fuse_cancel _ _ _ _ _ _ q1921 q107 (Int.negSucc 103999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1923 := Oom.fuse_both _ _ _ _ _ _ q1922 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1924 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q1925 := Oom.fuse_cancel _ _ _ _ _ _ q1924 q54 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1926 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q1927 := Oom.fuse_both _ _ _ _ _ _ q1925 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q1926
   have q1928 := Oom.fuse_pos _ _ _ _ _ _ q1927 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q829
   have q1929 := Oom.fuse_pos _ _ _ _ _ _ q1923 rfl rfl rfl true _ q1928 q1854
   have q1930 := Oom.fuse_right _ _ _ _ _ _ q503 q107 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
   have q1931 := Oom.fuse_cancel _ _ _ _ _ _ q1930 q160 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q1932 := Oom.fuse_both _ _ _ _ _ _ q1931 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1933 := Oom.fuse_pos _ _ _ _ _ _ q1932 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1929 q1856
   have q1934 := Oom.fuse_cancel _ _ _ _ _ _ q1833 q1884 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1935 := Oom.fuse_both _ _ _ _ _ _ q1934 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1936 := Oom.fuse_neg _ _ _ _ _ _ q1935 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1933
   let q1937 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1884 Oom.dotZ)
   have q1938 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1884 (Oom.dot (Int.ofNat 104) q604 Oom.dotZ)))) (Oom.Miss false q1937) _ q1897 q1919 q1936
   have q1939 := Oom.fuse_pos _ _ _ _ _ _ q1896 rfl rfl rfl true _ q1247 (Oom.FM.Forward.toHolds _ _ q1938)
   have q1940 := Oom.fuse_neg _ _ _ _ _ _ q1892 rfl rfl rfl false false q1939
   have q1941 := Oom.fuse_cancel _ _ _ _ _ _ q1834 q1883 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1942 := Oom.fuse_both _ _ _ _ _ _ q1941 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1943 := Oom.fuse_cancel _ _ _ _ _ _ q1838 q542 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1944 := Oom.fuse_both _ _ _ _ _ _ q1943 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1945 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor f.bits)
   have q1946 := Oom.fuse_pos _ _ _ _ _ _ q1944 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1933 q1945
   have q1947 := Oom.fuse_neg _ _ _ _ _ _ q1942 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1946
   have q1948 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1888 q1940 q1947)
   have q1949 := Oom.fuse_cancel _ _ _ _ _ _ q1862 q1883 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1950 := Oom.fuse_both _ _ _ _ _ _ q1949 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1951 := Oom.fuse_pos _ _ _ _ _ _ q1950 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1948
   let q1952 := Oom.L f.w
   have q1953 := Oom.fuse_left _ _ _ _ _ _ q1834 q1883 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1954 := Oom.fuse_cancel _ _ _ _ _ _ q1953 q1952 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1955 := Oom.fuse_both _ _ _ _ _ _ q1954 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1956 := Oom.fuse_neg _ _ _ _ _ _ q1955 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1951
   have q1957 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1952 (Oom.dot (Int.ofNat 1) q1883 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Focus.w_eq c f))) q1956
   have q1958 := Oom.fuse_cancel _ _ _ _ _ _ q1862 q1952 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1959 := Oom.fuse_both _ _ _ _ _ _ q1958 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1960 := Oom.fuse_pos _ _ _ _ _ _ q1959 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1957)
   have q1961 := Oom.fuse_left _ _ _ _ _ _ q1834 q1952 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1962 := Oom.fuse_cancel _ _ _ _ _ _ q1961 (Oom.L (Nat.card (Fin f.w))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1963 := Oom.fuse_both _ _ _ _ _ _ q1962 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1964 := Oom.fuse_neg _ _ _ _ _ _ q1963 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1960
   have q1965 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin f.w))) (Oom.dot (Int.ofNat 1) q1952 Oom.dotZ)))) _ q1881 q1964
   have q1966 := Oom.fuse_cancel _ _ _ _ _ _ q1862 (Oom.L (Nat.card (Fin f.w))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1967 := Oom.fuse_both _ _ _ _ _ _ q1966 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1968 := Oom.fuse_pos _ _ _ _ _ _ q1967 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1965)
   have q1970 := fun (q1969 : Fin f.w) => Nat.le_refl (width Bool)
   have q1971 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1972 := Oom.fuse_both _ _ _ _ _ _ q1971 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1973 := Oom.fuse_left _ _ _ _ _ _ q74 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1974 := Oom.fuse_cancel _ _ _ _ _ _ q1973 (Oom.L (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1975 := Oom.fuse_both _ _ _ _ _ _ q1974 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1976 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1977 := Oom.fuse_both _ _ _ _ _ _ q1976 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1978 := Oom.fuse_pos _ _ _ _ _ _ q1977 rfl rfl rfl true _ Oom.miss_zero q941
   have q1979 := Oom.fuse_neg _ _ _ _ _ _ q1975 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1978
   have q1980 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_bool)) q1979
   have q1981 := Oom.fuse_pos _ _ _ _ _ _ q1972 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1980)
   have q1982 := Oom.fuse_left _ _ _ _ _ _ q74 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1983 := Oom.fuse_cancel _ _ _ _ _ _ q1982 q1873 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1984 := Oom.fuse_both _ _ _ _ _ _ q1983 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1985 := Oom.fuse_neg _ _ _ _ _ _ q1984 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1981
   have q1986 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1873 (Oom.dot (Int.ofNat 1) (Oom.L (width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q1970)) q1985
   have q1987 := Oom.fuse_left _ _ _ _ _ _ q1839 (Oom.L (Nat.card (Fin f.w))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1988 := Oom.fuse_cancel _ _ _ _ _ _ q1987 q1873 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1989 := Oom.fuse_both _ _ _ _ _ _ q1988 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1990 := Oom.fuse_pos _ _ _ _ _ _ q1989 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1968 (Oom.FM.Forward.toHolds _ _ q1986)
   have q1991 := Oom.fuse_neg _ _ _ _ _ _ q1880 rfl rfl rfl false false q1990
   have q1992 := Oom.FM.Forward.lift2 _ _ _ q1876 q1991 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q1834 q1872 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1946)
   have q1993 := Oom.fuse_cancel _ _ _ _ _ _ q1862 q1872 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1994 := Oom.fuse_both _ _ _ _ _ _ q1993 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1995 := Oom.fuse_pos _ _ _ _ _ _ q1994 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1992)
   let q1996 := @Oom.L (@Finset.sum (Fin f.w) ℕ _ (@Finset.univ (Fin f.w) (Fintype.ofFinite (Fin f.w))) (fun i => width Bool))
   have q1997 := Oom.fuse_left _ _ _ _ _ _ q1834 q1872 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1998 := Oom.fuse_cancel _ _ _ _ _ _ q1997 q1996 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1999 := Oom.fuse_both _ _ _ _ _ _ q1998 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2000 := Oom.fuse_neg _ _ _ _ _ _ q1999 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1995
   have q2001 := @Oom.sum_bound (Fin f.w) (Fintype.ofFinite (Fin f.w)) (fun i => width Bool)
   have q2002 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1996 (Oom.dot (Int.ofNat 1) q1872 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2001) q2000
   have q2003 := Oom.fuse_cancel _ _ _ _ _ _ q1862 q1996 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2004 := Oom.fuse_both _ _ _ _ _ _ q2003 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2005 := Oom.fuse_pos _ _ _ _ _ _ q2004 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2002)
   let q2006 := Oom.L (tally fun (i : Fin f.w) => width Bool)
   have q2007 := Oom.fuse_left _ _ _ _ _ _ q1834 q1996 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2008 := Oom.fuse_cancel _ _ _ _ _ _ q2007 q2006 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2009 := Oom.fuse_both _ _ _ _ _ _ q2008 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2010 := Oom.fuse_neg _ _ _ _ _ _ q2009 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2005
   have q2011 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2006 (Oom.dot (Int.ofNat 1) q1996 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1870) q2010
   have q2012 := Oom.fuse_cancel _ _ _ _ _ _ q1862 q2006 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2013 := Oom.fuse_both _ _ _ _ _ _ q2012 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2014 := Oom.fuse_pos _ _ _ _ _ _ q2013 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2011)
   have q2015 := Oom.fuse_left _ _ _ _ _ _ q1834 q2006 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2016 := Oom.fuse_cancel _ _ _ _ _ _ q2015 q1863 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2017 := Oom.fuse_both _ _ _ _ _ _ q2016 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2018 := Oom.fuse_neg _ _ _ _ _ _ q2017 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2014
   have q2019 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1863 (Oom.dot (Int.ofNat 1) q2006 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1867)) q2018
   have q2020 := Oom.fuse_pos _ _ _ _ _ _ q1865 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2019)
   have q2021 := Oom.fuse_left _ _ _ _ _ _ q1834 q1863 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2022 := Oom.fuse_cancel _ _ _ _ _ _ q2021 q1806 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2023 := Oom.fuse_both _ _ _ _ _ _ q2022 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2024 := Oom.fuse_neg _ _ _ _ _ _ q2023 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2020
   have q2025 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1806 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1806 (Oom.dot (Int.ofNat 1) q1863 Oom.dotZ)))) _ q1832 q1860 q2024
   let q2027 := 1 + q1805 + q16
   let q2028 := Oom.L q2027
   let q2029 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2028 q1175)
   have q2046 := Oom.fuse_left _ _ _ _ _ _ q1324 q1806 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2047 := Oom.fuse_cancel _ _ _ _ _ _ q2046 q2028 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2048 := Oom.fuse_both _ _ _ _ _ _ q2047 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q2052 := fun (q2026 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q387 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q1468 → Oom.Miss true q1215 → Oom.Miss true q1039 → Oom.Miss true q2029 → False)
     (q2030 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2028 (Oom.dot (Int.ofNat 1) q1806 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2028 (Oom.dot
     (Int.ofNat 1) q1505 Oom.dotZ))) → False) (q2031 : Oom.Miss true q1617) (q2032 : Oom.Miss true q1780) (q2033 : Oom.Miss true q387) (q2034 : Oom.Miss true q547) (q2035 : Oom.Miss true q761) (q2036 : Oom.Miss true q764)
     (q2037 : Oom.Miss true q1468) (q2038 : Oom.Miss true q1215) (q2039 : Oom.Miss true q1039) (q2040 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1806 q1175))) (q2041 : Oom.Miss true q1509) => have q2044 := (fun
     (q2042 : Oom.Miss true q2029) => q2026 q2031 q2032 q2033 q2034 q2035 q2036 q2037 q2038 q2039 q2042 :); have q2051 := (fun (q2045 : Oom.Holds true q2029) => have q2049 := (Oom.fuse_pos _ _ _ _ _ _ q2048 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2040 q2045 :); (q2030 q2049 (@Oom.fuse_pos _ _ _ _ q2029 q1509 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q1175 _ q1574 q2028 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
     (@Eq.refl ℤ (Int.ofNat 5))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2041 q2045) :) :); (Oom.pivot _ _ q2044 q2051 :)
   let q2054 := Oom.L (q851 * q2027)
   let q2055 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2054 q546)
   have q2071 := Oom.fuse_left _ _ _ _ _ _ q1602 q2028 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2072 := Oom.fuse_cancel _ _ _ _ _ _ q2071 q2054 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2073 := Oom.fuse_both _ _ _ _ _ _ q2072 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2077 := fun (q2053 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q387 → Oom.Miss true q2055 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q1468 → Oom.Miss true q1215 → Oom.Miss true q1039 → False)
     (q2056 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2054 (Oom.dot (Int.ofNat 1) q2028 q1585))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2054 Oom.dotZ)) → False)
     (q2057 : Oom.Miss true q1617) (q2058 : Oom.Miss true q1780) (q2059 : Oom.Miss true q387) (q2060 : Oom.Miss true q547) (q2061 : Oom.Miss true q761) (q2062 : Oom.Miss true q764) (q2063 : Oom.Miss true q1468) (q2064 : Oom.Miss true q1215)
     (q2065 : Oom.Miss true q1039) (q2066 : Oom.Miss true q2029) => have q2069 := (fun (q2067 : Oom.Miss true q2055) => q2053 q2057 q2058 q2059 q2067 q2060 q2061 q2062 q2063 q2064 q2065 :); have q2076 := (fun
     (q2070 : Oom.Holds true q2055) => have q2074 := (Oom.fuse_pos _ _ _ _ _ _ q2073 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2066 q2070 :); (q2056 q2074 (@Oom.fuse_pos _ _ _ _ q2055 q547
     (@Oom.fuse_both _ _ _ _ _ q546 (@Oom.fuse_cancel _ _ _ _ q546 q546 q1323 q2054 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2060 q2070) :) :);
     (Oom.pivot _ _ q2069 q2076 :)
   let q2079 := Oom.L q24
   let q2080 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2079 (Oom.dot (Int.ofNat 1) q2054 Oom.dotZ))
   let q2082 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2079 q546)
   have q2096 := Oom.fuse_right _ _ _ _ _ _ q1057 q2054 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2097 := Oom.fuse_cancel _ _ _ _ _ _ q2096 q2079 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2098 := Oom.fuse_both _ _ _ _ _ _ q2097 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2102 := fun (q2078 : Oom.Miss false q2080 → False)
     (q2081 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q387 → Oom.Miss true q2082 → Oom.Miss true q547 → Oom.Miss true q761 → Oom.Miss true q764 → Oom.Miss true q1468 → Oom.Miss true q1215 → Oom.Miss true q1039 → False)
     (q2083 : Oom.Miss true q1617) (q2084 : Oom.Miss true q1780) (q2085 : Oom.Miss true q387) (q2086 : Oom.Miss true q2055) (q2087 : Oom.Miss true q547) (q2088 : Oom.Miss true q761) (q2089 : Oom.Miss true q764) (q2090 : Oom.Miss true q1468)
     (q2091 : Oom.Miss true q1215) (q2092 : Oom.Miss true q1039) => have q2094 := (fun (q2093 : Oom.Miss false q2080) => q2078 q2093 :); have q2101 := (fun (q2095 : Oom.Holds false q2080) => have q2099 := (Oom.fuse_pos _ _ _ _ _ _ q2098
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2086 q2095 :); (q2081 q2083 q2084 q2085 q2099 q2087 q2088 q2089 q2090 q2091 q2092 :) :); (Oom.pivot _ _ q2094 q2101 :)
   have q2103 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q24))
   have q2104 := Oom.fuse_right _ _ _ _ _ _ q74 q2054 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q2105 := Oom.L q22
   have q2106 := Oom.fuse_left _ _ _ _ _ _ q2104 q2105 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2107 := Oom.fuse_cancel _ _ _ _ _ _ q2106 q2079 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2108 := Oom.fuse_both _ _ _ _ _ _ q2107 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2109 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q22))
   have q2110 := Oom.fuse_cancel _ _ _ _ _ _ q83 q2054 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2111 := Oom.fuse_cancel _ _ _ _ _ _ q2110 (Oom.L q21) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2112 := Oom.fuse_both _ _ _ _ _ _ q2111 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2113 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q21) (Oom.dot (Int.ofNat 1) q2054 Oom.dotZ))) (@Oom.Laws.L_leRow q21 _ (@Oom.eq_le q21 _ rfl))
   have q2114 := Oom.fuse_pos _ _ _ _ _ _ q2112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2113
   have q2115 := Oom.fuse_left _ _ _ _ _ _ q2104 (Oom.L q21) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2116 := Oom.fuse_cancel _ _ _ _ _ _ q2115 q2105 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2117 := Oom.fuse_both _ _ _ _ _ _ q2116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2118 := Oom.fuse_neg _ _ _ _ _ _ q2117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2114
   have q2119 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2105 (Oom.dot (Int.ofNat 1) (Oom.L q21) Oom.dotZ)))) _ _ (And.right q2109) q2118 (@Oom.FM.Forward.constImp _ _ q1665)
   have q2120 := Oom.fuse_cancel _ _ _ _ _ _ q2110 q2105 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2121 := Oom.fuse_both _ _ _ _ _ _ q2120 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2122 := Oom.fuse_pos _ _ _ _ _ _ q2121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2119)
   have q2123 := Oom.fuse_neg _ _ _ _ _ _ q2108 rfl rfl rfl false false q2122
   have q2124 := @Eq.refl ℕ (@Finset.sum (Fin q3 × Fin f.b) ℕ _ (@Finset.univ (Fin q3 × Fin f.b) (Fintype.ofFinite (Fin q3 × Fin f.b))) (fun i => 0))
   have q2125 := Oom.eq_le (tally fun (i : Fin q3 × Fin f.b) => OfNat.ofNat (nat_lit 0)) _ q2124
   have q2126 := @Eq.refl ℕ (q14 * peak fun (i : Fin q3 × Fin f.b) => OfNat.ofNat (nat_lit 0))
   have q2127 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q2126))
   have q2129 := peak_le (fun (q2128 : Fin q3 × Fin f.b) => Nat.le_refl 0)
   have q2130 := Oom.fuse_cancel _ _ _ _ _ _ q1652 (Oom.L (peak fun (i : Fin q3 × Fin f.b) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2131 := Oom.fuse_both _ _ _ _ _ _ q2130 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2132 := Oom.fuse_neg _ _ _ _ _ _ q2131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1657
   have q2133 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Fin q3 × Fin f.b) => OfNat.ofNat (nat_lit 0))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L
     (OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2129) q2132
   have q2134 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L (peak fun (i : Fin q3 × Fin f.b) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2135 := Oom.fuse_both _ _ _ _ _ _ q2134 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2136 := Oom.fuse_pos _ _ _ _ _ _ q2135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2133)
   let q2137 := Oom.L (q14 * peak fun (i : Fin q3 × Fin f.b) => OfNat.ofNat (nat_lit 0))
   let q2138 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2137 Oom.dotZ)
   have q2139 := Oom.FM.Forward.constImp (Oom.Miss false q2138) _ q2136
   have q2140 := Oom.FM.Forward.lift2 (Oom.Miss false q2138) _ _ q2127 (@Oom.FM.Forward.trivialImp _) q2139
   have q2141 := Oom.fuse_cancel _ _ _ _ _ _ q83 q2137 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2142 := Oom.fuse_both _ _ _ _ _ _ q2141 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q2143 := Oom.fuse_pos _ _ _ _ _ _ q2142 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2140)
   have q2144 := Oom.fuse_left _ _ _ _ _ _ q74 q2137 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2145 := Oom.fuse_cancel _ _ _ _ _ _ q2144 (@Oom.L (@Finset.sum (Fin q3 × Fin f.b) ℕ _ (@Finset.univ (Fin q3 × Fin f.b) (Fintype.ofFinite (Fin q3 × Fin f.b))) (fun i => 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2146 := Oom.fuse_both _ _ _ _ _ _ q2145 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2147 := Oom.fuse_neg _ _ _ _ _ _ q2146 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2143
   have q2148 := @Oom.sum_bound (Fin q3 × Fin f.b) (Fintype.ofFinite (Fin q3 × Fin f.b)) (fun i => 0)
   have q2149 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin q3 × Fin f.b) ℕ _ (@Finset.univ (Fin q3 × Fin f.b) (Fintype.ofFinite (Fin q3 × Fin f.b))) (fun i =>
     0))) (Oom.dot (Int.ofNat 1) q2137 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2148) q2147
   have q2150 := Oom.fuse_cancel _ _ _ _ _ _ q83 (@Oom.L (@Finset.sum (Fin q3 × Fin f.b) ℕ _ (@Finset.univ (Fin q3 × Fin f.b) (Fintype.ofFinite (Fin q3 × Fin f.b))) (fun i => 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2151 := Oom.fuse_both _ _ _ _ _ _ q2150 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q2152 := Oom.fuse_pos _ _ _ _ _ _ q2151 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2149)
   have q2153 := Oom.fuse_left _ _ _ _ _ _ q74 (@Oom.L (@Finset.sum (Fin q3 × Fin f.b) ℕ _ (@Finset.univ (Fin q3 × Fin f.b) (Fintype.ofFinite (Fin q3 × Fin f.b))) (fun i => 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2154 := Oom.fuse_cancel _ _ _ _ _ _ q2153 (Oom.L (tally fun (i : Fin q3 × Fin f.b) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2155 := Oom.fuse_both _ _ _ _ _ _ q2154 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2156 := Oom.fuse_neg _ _ _ _ _ _ q2155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2152
   have q2157 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : Fin q3 × Fin f.b) => OfNat.ofNat (nat_lit 0))) (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum
     (Fin q3 × Fin f.b) ℕ _ (@Finset.univ (Fin q3 × Fin f.b) (Fintype.ofFinite (Fin q3 × Fin f.b))) (fun i => 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2125) q2156
   have q2158 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L (tally fun (i : Fin q3 × Fin f.b) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2159 := Oom.fuse_both _ _ _ _ _ _ q2158 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2160 := Oom.fuse_pos _ _ _ _ _ _ q2159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2157)
   have q2161 := Oom.FM.Forward.constImp (Oom.Miss false q2080) _ q2160
   have q2162 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2079 (Oom.dot (Int.ofNat 1) q2105 Oom.dotZ)))) _ _ (And.left q2103) q2123 q2161
   let q2165 := Oom.dot (Int.ofNat 3) Oom.dotU q760
   let q2166 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q763)
   let q2167 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q1467)
   let q2168 := Oom.dot (Int.ofNat 1) (Oom.L 16) q760
   let q2169 := Oom.dot (Int.ofNat 4) Oom.dotU q2168
   have q2184 := Oom.fuse_left _ _ _ _ _ _ q1057 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2185 := Oom.fuse_left _ _ _ _ _ _ q2184 q757 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2186 := Oom.fuse_cancel _ _ _ _ _ _ q2185 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2187 := Oom.fuse_both _ _ _ _ _ _ q2186 Oom.dotU (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 9) rfl
   have q2189 := Oom.fuse_left _ _ _ _ _ _ q1057 q757 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2190 := Oom.fuse_left _ _ _ _ _ _ q2189 q1465 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2191 := Oom.fuse_cancel _ _ _ _ _ _ q2190 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2192 := Oom.fuse_both _ _ _ _ _ _ q2191 Oom.dotU (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 9) rfl
   have q2194 := Oom.fuse_left _ _ _ _ _ _ q2189 q1211 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2195 := Oom.fuse_cancel _ _ _ _ _ _ q2194 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2196 := Oom.fuse_both _ _ _ _ _ _ q2195 Oom.dotU (Int.ofNat 6) (Int.ofNat 4) (Int.ofNat 10) rfl
   have q2198 := Oom.fuse_left _ _ _ _ _ _ q2189 q1034 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2199 := Oom.fuse_cancel _ _ _ _ _ _ q2198 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2200 := Oom.fuse_both _ _ _ _ _ _ q2199 Oom.dotU (Int.ofNat 6) (Int.ofNat 4) (Int.ofNat 10) rfl
   have q2204 := fun (q2163 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ)) → False)
     (q2164 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q387 → Oom.Miss true q2082 → Oom.Miss true q547 → Oom.Miss true q2165 → Oom.Miss true q2166 → Oom.Miss true q2167 → Oom.Miss true q2169 → Oom.Miss true (Oom.dot
     (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q1214)) → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q1038)) → False) (q2170 : Oom.Miss true q1617) (q2171 : Oom.Miss true q1780)
     (q2172 : Oom.Miss true q387) (q2173 : Oom.Miss true q2082) (q2174 : Oom.Miss true q547) (q2175 : Oom.Miss true q761) (q2176 : Oom.Miss true q764) (q2177 : Oom.Miss true q1468) (q2178 : Oom.Miss true q1215)
     (q2179 : Oom.Miss true q1039) => have q2181 := (fun (q2180 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => q2163 q2180 :); have q2183 := (Oom.weaken true true (Int.ofNat 3)
     (Int.ofNat 8) q760 rfl q2175 :); have q2203 := (fun (q2182 : Oom.Holds false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) =>
     have q2188 := (Oom.fuse_pos _ _ _ _ _ _ q2187 rfl rfl rfl true _ q2176 q2182 :); have q2193 := (Oom.fuse_pos _ _ _ _ _ _ q2192 rfl rfl rfl true _ q2177 q2182 :); have q2197 := (Oom.fuse_pos _ _ _ _ _ _ q2196 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2178 q2182 :); have q2201 := (Oom.fuse_pos _ _ _ _ _ _ q2200 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2179 q2182 :);
     (q2164 q2170 q2171 q2172 q2173 q2174 q2183 q2188 q2193 (@Oom.fuse_pos _ _ _ q2169 _ q761 (@Oom.fuse_both _ _ _ q2168 _ q760 (@Oom.fuse_cancel _ _ _ q760 _ q760 q2189 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2175 q2182) q2197 q2201 :) :); (Oom.pivot _ _ q2181 q2203 :)
   have q2205 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 16) 4 (@Eq.refl Bool true)
   let q2207 := Oom.L (Nat.clog 2 f.b + Nat.clog 2 q3)
   let q2208 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q2207 q2168)
   have q2225 := Oom.fuse_right _ _ _ _ _ _ q1323 q757 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2226 := Oom.fuse_left _ _ _ _ _ _ q2225 q1211 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2227 := Oom.fuse_right _ _ _ _ _ _ q2226 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2228 := Oom.fuse_cancel _ _ _ _ _ _ q2227 q2207 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2229 := Oom.fuse_both _ _ _ _ _ _ q2228 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) rfl
   have q2231 := Oom.fuse_left _ _ _ _ _ _ q2225 q1034 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2232 := Oom.fuse_right _ _ _ _ _ _ q2231 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2233 := Oom.fuse_cancel _ _ _ _ _ _ q2232 q2207 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2234 := Oom.fuse_both _ _ _ _ _ _ q2233 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q2237 := fun (q2206 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q387 → Oom.Miss true q2082 → Oom.Miss true q547 → Oom.Miss true q2165 → Oom.Miss true q2166 → Oom.Miss true q2167 → Oom.Miss true q2169 → Oom.Miss true q2208 → False)
     (q2209 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2207 q1295)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2207 q1208)) → False) (q2210 : Oom.Miss true q1617)
     (q2211 : Oom.Miss true q1780) (q2212 : Oom.Miss true q387) (q2213 : Oom.Miss true q2082) (q2214 : Oom.Miss true q547) (q2215 : Oom.Miss true q2165) (q2216 : Oom.Miss true q2166) (q2217 : Oom.Miss true q2167)
     (q2218 : Oom.Miss true q2169) (q2219 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q1214))) (q2220 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q1038))) =>
     have q2223 := (fun (q2221 : Oom.Miss true q2208) => q2206 q2210 q2211 q2212 q2213 q2214 q2215 q2216 q2217 q2218 q2221 :); have q2236 := (fun (q2224 : Oom.Holds true q2208) =>
     have q2230 := (Oom.fuse_pos _ _ _ _ _ _ q2229 rfl rfl rfl false _ q2219 q2224 :); have q2235 := (Oom.fuse_pos _ _ _ _ _ _ q2234 rfl rfl rfl false _ q2220 q2224 :); (q2209 q2230 q2235 :) :); (Oom.pivot _ _ q2223 q2236 :)
   let q2239 := f.b * q3
   let q2240 := Oom.L (Nat.clog 2 q2239)
   let q2241 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2240 (Oom.dot (Int.ofNat 1) q2207 Oom.dotZ))
   let q2243 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q2240 q2168)
   have q2257 := Oom.fuse_left _ _ _ _ _ _ q2189 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2258 := Oom.fuse_right _ _ _ _ _ _ q2257 q2207 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2259 := Oom.fuse_cancel _ _ _ _ _ _ q2258 q2240 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2260 := Oom.fuse_both _ _ _ _ _ _ q2259 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q2264 := fun (q2238 : Oom.Miss false q2241 → False)
     (q2242 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q387 → Oom.Miss true q2082 → Oom.Miss true q547 → Oom.Miss true q2165 → Oom.Miss true q2166 → Oom.Miss true q2167 → Oom.Miss true q2169 → Oom.Miss true q2243 → False)
     (q2244 : Oom.Miss true q1617) (q2245 : Oom.Miss true q1780) (q2246 : Oom.Miss true q387) (q2247 : Oom.Miss true q2082) (q2248 : Oom.Miss true q547) (q2249 : Oom.Miss true q2165) (q2250 : Oom.Miss true q2166)
     (q2251 : Oom.Miss true q2167) (q2252 : Oom.Miss true q2169) (q2253 : Oom.Miss true q2208) => have q2255 := (fun (q2254 : Oom.Miss false q2241) => q2238 q2254 :); have q2263 := (fun (q2256 : Oom.Holds false q2241) =>
     have q2261 := (Oom.fuse_pos _ _ _ _ _ _ q2260 rfl rfl rfl true _ q2253 q2256 :); (q2242 q2244 q2245 q2246 q2247 q2248 q2249 q2250 q2251 q2252 q2261 :) :); (Oom.pivot _ _ q2255 q2263 :)
   let q2267 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) q2168)
   have q2283 := fun (q2265 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ)) → False)
     (q2266 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q387 → Oom.Miss true q2082 → Oom.Miss true q547 → Oom.Miss true q2165 → Oom.Miss true q2166 → Oom.Miss true q2167 → Oom.Miss true q2267 → Oom.Miss true q2243 → False)
     (q2268 : Oom.Miss true q1617) (q2269 : Oom.Miss true q1780) (q2270 : Oom.Miss true q387) (q2271 : Oom.Miss true q2082) (q2272 : Oom.Miss true q547) (q2273 : Oom.Miss true q2165) (q2274 : Oom.Miss true q2166)
     (q2275 : Oom.Miss true q2167) (q2276 : Oom.Miss true q2169) (q2277 : Oom.Miss true q2243) => have q2279 := (fun (q2278 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) =>
     q2265 q2278 :); have q2282 := (fun (q2280 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => q2266 q2268 q2269 q2270 q2271 q2272 q2273 q2274 q2275
     (@Oom.fuse_pos _ _ _ q2267 _ q2169 (@Oom.fuse_both _ _ _ _ _ q2168 (@Oom.fuse_cancel _ _ _ q2168 _ q2168 q2257 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q2276 q2280) q2277 :); (Oom.pivot _ _ q2279 q2282 :)
   have q2284 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
   have q2285 := Oom.fuse_cancel _ _ _ _ _ _ q1652 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2286 := Oom.fuse_both _ _ _ _ _ _ q2285 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2287 := Oom.fuse_neg _ _ _ _ _ _ q2286 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1657
   have q2288 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q2284)) q2287
   let q2290 := max (Nat.clog 2 q2239) (Nat.clog 2 1)
   let q2291 := Oom.L q2290
   let q2292 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q2291 q2168)
   have q2308 := Oom.fuse_right _ _ _ _ _ _ q2225 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2309 := Oom.fuse_left _ _ _ _ _ _ q2308 q2240 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2310 := Oom.fuse_cancel _ _ _ _ _ _ q2309 q2291 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2311 := Oom.fuse_both _ _ _ _ _ _ q2310 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q2313 := Oom.fuse_left _ _ _ _ _ _ q2308 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2314 := Oom.fuse_cancel _ _ _ _ _ _ q2313 q2291 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2315 := Oom.fuse_both _ _ _ _ _ _ q2314 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q2318 := fun (q2289 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q387 → Oom.Miss true q2082 → Oom.Miss true q547 → Oom.Miss true q2165 → Oom.Miss true q2166 → Oom.Miss true q2167 → Oom.Miss true q2267 → Oom.Miss true q2292 → False)
     (q2293 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2291 (Oom.dot (Int.ofNat 1) q2240 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2291 (Oom.dot (Int.ofNat 1)
     (Oom.L (Nat.clog 2 1)) Oom.dotZ))) → False) (q2294 : Oom.Miss true q1617) (q2295 : Oom.Miss true q1780) (q2296 : Oom.Miss true q387) (q2297 : Oom.Miss true q2082) (q2298 : Oom.Miss true q547) (q2299 : Oom.Miss true q2165)
     (q2300 : Oom.Miss true q2166) (q2301 : Oom.Miss true q2167) (q2302 : Oom.Miss true q2267) (q2303 : Oom.Miss true q2243) => have q2306 := (fun (q2304 : Oom.Miss true q2292) =>
     q2289 q2294 q2295 q2296 q2297 q2298 q2299 q2300 q2301 q2302 q2304 :); have q2317 := (fun (q2307 : Oom.Holds true q2292) => have q2312 := (Oom.fuse_pos _ _ _ _ _ _ q2311 rfl rfl rfl false _ q2303 q2307 :);
     have q2316 := (Oom.fuse_pos _ _ _ _ _ _ q2315 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2302 q2307 :); (q2293 q2312 q2316 :) :); (Oom.pivot _ _ q2306 q2317 :)
   let q2320 := Oom.L (q2290 + 1)
   let q2321 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2320 q2168)
   have q2337 := Oom.fuse_left _ _ _ _ _ _ q2308 q2291 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2338 := Oom.fuse_cancel _ _ _ _ _ _ q2337 q2320 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2339 := Oom.fuse_both _ _ _ _ _ _ q2338 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q2341 := Oom.fuse_right _ _ _ _ _ _ q1387 q757 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2342 := Oom.fuse_right _ _ _ _ _ _ q2341 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2343 := Oom.fuse_cancel _ _ _ _ _ _ q2342 q2320 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2344 := Oom.fuse_both _ _ _ _ _ _ q2343 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q2347 := fun (q2319 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q387 → Oom.Miss true q2082 → Oom.Miss true q547 → Oom.Miss true q2165 → Oom.Miss true q2321 → Oom.Miss true q2166 → Oom.Miss true q2167 → Oom.Miss true q2267 → False)
     (q2322 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2320 (Oom.dot (Int.ofNat 1) q2291 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2320 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → False) (q2323 : Oom.Miss true q1617) (q2324 : Oom.Miss true q1780) (q2325 : Oom.Miss true q387) (q2326 : Oom.Miss true q2082) (q2327 : Oom.Miss true q547) (q2328 : Oom.Miss true q2165)
     (q2329 : Oom.Miss true q2166) (q2330 : Oom.Miss true q2167) (q2331 : Oom.Miss true q2267) (q2332 : Oom.Miss true q2292) => have q2335 := (fun (q2333 : Oom.Miss true q2321) =>
     q2319 q2323 q2324 q2325 q2326 q2327 q2328 q2333 q2329 q2330 q2331 :); have q2346 := (fun (q2336 : Oom.Holds true q2321) => have q2340 := (Oom.fuse_pos _ _ _ _ _ _ q2339 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q2332 q2336 :); have q2345 := (Oom.fuse_pos _ _ _ _ _ _ q2344 rfl rfl rfl false _ q2329 q2336 :); (q2322 q2340 q2345 :) :); (Oom.pivot _ _ q2335 q2346 :)
   let q2349 := Nat.clog 2 (q2239 + 1)
   let q2350 := Oom.L q2349
   let q2351 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2350 (Oom.dot (Int.ofNat 1) q2320 Oom.dotZ))
   let q2353 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2350 q2168)
   have q2367 := Oom.fuse_right _ _ _ _ _ _ q2257 q2320 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2368 := Oom.fuse_cancel _ _ _ _ _ _ q2367 q2350 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2369 := Oom.fuse_both _ _ _ _ _ _ q2368 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2373 := fun (q2348 : Oom.Miss false q2351 → False)
     (q2352 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q387 → Oom.Miss true q2082 → Oom.Miss true q547 → Oom.Miss true q2165 → Oom.Miss true q2353 → Oom.Miss true q2166 → Oom.Miss true q2167 → Oom.Miss true q2267 → False)
     (q2354 : Oom.Miss true q1617) (q2355 : Oom.Miss true q1780) (q2356 : Oom.Miss true q387) (q2357 : Oom.Miss true q2082) (q2358 : Oom.Miss true q547) (q2359 : Oom.Miss true q2165) (q2360 : Oom.Miss true q2321)
     (q2361 : Oom.Miss true q2166) (q2362 : Oom.Miss true q2167) (q2363 : Oom.Miss true q2267) => have q2365 := (fun (q2364 : Oom.Miss false q2351) => q2348 q2364 :); have q2372 := (fun (q2366 : Oom.Holds false q2351) =>
     have q2370 := (Oom.fuse_pos _ _ _ _ _ _ q2369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2360 q2366 :); (q2352 q2354 q2355 q2356 q2357 q2358 q2359 q2370 q2361 q2362 q2363 :) :); (Oom.pivot _ _ q2365 q2372 :)
   let q2375 := peak fun (s : (Fin q3 × Fin f.b → Prop) × (Fin f.b → Fin f.b) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => pop s.1
   let q2376 := Oom.L (Nat.clog 2 q2375)
   let q2377 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2376 q1506)
   have q2392 := Oom.fuse_right _ _ _ _ _ _ q2189 q1465 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2393 := Oom.fuse_left _ _ _ _ _ _ q2392 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2394 := Oom.fuse_cancel _ _ _ _ _ _ q2393 q2376 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2395 := Oom.fuse_both _ _ _ _ _ _ q2394 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q2399 := fun (q2374 : Oom.Miss false q2377 → False)
     (q2378 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q387 → Oom.Miss true q2082 → Oom.Miss true q547 → Oom.Miss true q2165 → Oom.Miss true q2353 → Oom.Miss true q2166 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU
     (Oom.dot (Int.ofNat 1) q2376 q2168)) → Oom.Miss true q2267 → False) (q2379 : Oom.Miss true q1617) (q2380 : Oom.Miss true q1780) (q2381 : Oom.Miss true q387) (q2382 : Oom.Miss true q2082) (q2383 : Oom.Miss true q547)
     (q2384 : Oom.Miss true q2165) (q2385 : Oom.Miss true q2353) (q2386 : Oom.Miss true q2166) (q2387 : Oom.Miss true q2167) (q2388 : Oom.Miss true q2267) => have q2390 := (fun (q2389 : Oom.Miss false q2377) => q2374 q2389 :);
     have q2398 := (fun (q2391 : Oom.Holds false q2377) => have q2396 := (Oom.fuse_pos _ _ _ _ _ _ q2395 rfl rfl rfl true _ q2387 q2391 :); (q2378 q2379 q2380 q2381 q2382 q2383 q2384 q2385 q2386 q2396 q2388 :) :);
     (Oom.pivot _ _ q2390 q2398 :)
   have q2402 := fun (q2400 : (Fin q3 × Fin f.b → Prop) × (Fin f.b → Fin f.b) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => Nat.le_trans (@pop_le _ q23 q2400.1)
     (Nat.le_refl q14)
   have q2403 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q2402))
   have q2404 := Oom.fuse_left _ _ _ _ _ _ q1538 q1505 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2405 := Oom.fuse_cancel _ _ _ _ _ _ q2404 q2376 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2406 := Oom.fuse_both _ _ _ _ _ _ q2405 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2407 := Oom.fuse_cancel _ _ _ _ _ _ q1542 q1505 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2408 := Oom.fuse_both _ _ _ _ _ _ q2407 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2409 := Oom.fuse_pos _ _ _ _ _ _ q2408 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1548)
   have q2410 := Oom.fuse_neg _ _ _ _ _ _ q2406 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2409
   have q2411 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2376 (Oom.dot (Int.ofNat 1) q1505 Oom.dotZ)))) _ q2403 q2410
   let q2413 := max (Nat.clog 2 q2375) (Nat.clog 2 1)
   let q2414 := Oom.L q2413
   let q2415 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q2414 q2168)
   have q2431 := Oom.fuse_left _ _ _ _ _ _ q2308 q2376 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2432 := Oom.fuse_cancel _ _ _ _ _ _ q2431 q2414 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2433 := Oom.fuse_both _ _ _ _ _ _ q2432 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q2437 := fun (q2412 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q387 → Oom.Miss true q2082 → Oom.Miss true q547 → Oom.Miss true q2165 → Oom.Miss true q2353 → Oom.Miss true q2415 → Oom.Miss true q2166 → False)
     (q2416 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2414 (Oom.dot (Int.ofNat 1) q2376 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2414 (Oom.dot (Int.ofNat 1)
     (Oom.L (Nat.clog 2 1)) Oom.dotZ))) → False) (q2417 : Oom.Miss true q1617) (q2418 : Oom.Miss true q1780) (q2419 : Oom.Miss true q387) (q2420 : Oom.Miss true q2082) (q2421 : Oom.Miss true q547) (q2422 : Oom.Miss true q2165)
     (q2423 : Oom.Miss true q2353) (q2424 : Oom.Miss true q2166) (q2425 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q2376 q2168))) (q2426 : Oom.Miss true q2267) => have q2429 := (fun
     (q2427 : Oom.Miss true q2415) => q2412 q2417 q2418 q2419 q2420 q2421 q2422 q2423 q2427 q2424 :); have q2436 := (fun (q2430 : Oom.Holds true q2415) => have q2434 := (Oom.fuse_pos _ _ _ _ _ _ q2433 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2425 q2430 :); (q2416 q2434 (@Oom.fuse_pos _ _ _ _ q2415 q2267 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q2168 _ q2313 q2414 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
     (@Eq.refl ℤ (Int.ofNat 5))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2426 q2430) :) :); (Oom.pivot _ _ q2429 q2436 :)
   let q2439 := Oom.L (q2413 + 1)
   let q2440 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2439 q2168)
   have q2455 := Oom.fuse_left _ _ _ _ _ _ q2308 q2414 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2456 := Oom.fuse_cancel _ _ _ _ _ _ q2455 q2439 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2457 := Oom.fuse_both _ _ _ _ _ _ q2456 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q2461 := fun (q2438 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q387 → Oom.Miss true q2082 → Oom.Miss true q547 → Oom.Miss true q2165 → Oom.Miss true q2353 → Oom.Miss true q2440 → False) (q2441 : Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2439 (Oom.dot (Int.ofNat 1) q2414 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2439 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → False) (q2442 : Oom.Miss true q1617) (q2443 : Oom.Miss true q1780) (q2444 : Oom.Miss true q387) (q2445 : Oom.Miss true q2082) (q2446 : Oom.Miss true q547) (q2447 : Oom.Miss true q2165)
     (q2448 : Oom.Miss true q2353) (q2449 : Oom.Miss true q2415) (q2450 : Oom.Miss true q2166) => have q2453 := (fun (q2451 : Oom.Miss true q2440) => q2438 q2442 q2443 q2444 q2445 q2446 q2447 q2448 q2451 :); have q2460 := (fun
     (q2454 : Oom.Holds true q2440) => have q2458 := (Oom.fuse_pos _ _ _ _ _ _ q2457 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2449 q2454 :); (q2441 q2458 (@Oom.fuse_pos _ _ _ _ q2440 q2166
     (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q2168 _ q2342 q2439 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 5))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2450 q2454) :) :);
     (Oom.pivot _ _ q2453 q2460 :)
   let q2463 := Oom.L q25
   let q2464 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2463 (Oom.dot (Int.ofNat 1) q2439 Oom.dotZ))
   have q2477 := Oom.fuse_right _ _ _ _ _ _ q2257 q2439 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2478 := Oom.fuse_cancel _ _ _ _ _ _ q2477 q2463 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2479 := Oom.fuse_both _ _ _ _ _ _ q2478 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2483 := fun (q2462 : Oom.Miss false q2464 → False) (q2465 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q387 → Oom.Miss true q2082 → Oom.Miss true q547 → Oom.Miss true q2165 → Oom.Miss true q2353 → Oom.Miss true
     (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2463 q2168)) → False) (q2466 : Oom.Miss true q1617) (q2467 : Oom.Miss true q1780) (q2468 : Oom.Miss true q387) (q2469 : Oom.Miss true q2082) (q2470 : Oom.Miss true q547)
     (q2471 : Oom.Miss true q2165) (q2472 : Oom.Miss true q2353) (q2473 : Oom.Miss true q2440) => have q2475 := (fun (q2474 : Oom.Miss false q2464) => q2462 q2474 :); have q2482 := (fun (q2476 : Oom.Holds false q2464) =>
     have q2480 := (Oom.fuse_pos _ _ _ _ _ _ q2479 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2473 q2476 :); (q2465 q2466 q2467 q2468 q2469 q2470 q2471 q2472 q2480 :) :); (Oom.pivot _ _ q2475 q2482 :)
   have q2484 := Oom.fuse_right _ _ _ _ _ _ q74 q2439 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2485 := Oom.fuse_left _ _ _ _ _ _ q2484 (Oom.L (Nat.clog 2 (q2375 + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2486 := Oom.fuse_cancel _ _ _ _ _ _ q2485 q2463 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2487 := Oom.fuse_both _ _ _ _ _ _ q2486 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2488 := Oom.fuse_cancel _ _ _ _ _ _ q83 q2439 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2489 := Oom.fuse_cancel _ _ _ _ _ _ q2488 (Oom.L (Nat.clog 2 (q2375 + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2490 := Oom.fuse_both _ _ _ _ _ _ q2489 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2491 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (q2375 + 1))) (Oom.dot (Int.ofNat 1) q2439 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.add q2375 _))
   have q2492 := Oom.fuse_pos _ _ _ _ _ _ q2490 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2491
   have q2493 := Oom.fuse_neg _ _ _ _ _ _ q2487 rfl rfl rfl false false q2492
   have q2494 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2463 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (q2375 + 1))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow q25 _
     (@Oom.eq_le q25 _ rfl)) q2493
   let q2496 := max q2349 q25
   let q2497 := Oom.L q2496
   let q2498 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2497 q2168)
   have q2511 := Oom.fuse_left _ _ _ _ _ _ q2308 q2350 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2512 := Oom.fuse_cancel _ _ _ _ _ _ q2511 q2497 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2513 := Oom.fuse_both _ _ _ _ _ _ q2512 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2515 := Oom.fuse_left _ _ _ _ _ _ q2308 q2463 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2516 := Oom.fuse_cancel _ _ _ _ _ _ q2515 q2497 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2517 := Oom.fuse_both _ _ _ _ _ _ q2516 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2520 := fun (q2495 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q387 → Oom.Miss true q2082 → Oom.Miss true q547 → Oom.Miss true q2498 → Oom.Miss true q2165 → False) (q2499 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2497 (Oom.dot (Int.ofNat 1) q2350 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2497 (Oom.dot (Int.ofNat 1) q2463 Oom.dotZ))) → False)
     (q2500 : Oom.Miss true q1617) (q2501 : Oom.Miss true q1780) (q2502 : Oom.Miss true q387) (q2503 : Oom.Miss true q2082) (q2504 : Oom.Miss true q547) (q2505 : Oom.Miss true q2165) (q2506 : Oom.Miss true q2353) (q2507 : Oom.Miss true
     (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2463 q2168))) => have q2509 := (fun (q2508 : Oom.Miss true q2498) => q2495 q2500 q2501 q2502 q2503 q2504 q2508 q2505 :); have q2519 := (fun (q2510 : Oom.Holds true q2498) =>
     have q2514 := (Oom.fuse_pos _ _ _ _ _ _ q2513 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2506 q2510 :); have q2518 := (Oom.fuse_pos _ _ _ _ _ _ q2517 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q2507 q2510 :); (q2499 q2514 q2518 :) :); (Oom.pivot _ _ q2509 q2519 :)
   let q2522 := 16 * q2496
   let q2523 := Oom.L q2522
   let q2524 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2523 q760)
   have q2536 := Oom.fuse_left _ _ _ _ _ _ q2225 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2537 := Oom.fuse_left _ _ _ _ _ _ q2536 q2497 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2538 := Oom.fuse_cancel _ _ _ _ _ _ q2537 q2523 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2539 := Oom.fuse_both _ _ _ _ _ _ q2538 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2543 := fun (q2521 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q387 → Oom.Miss true q2082 → Oom.Miss true q2524 → Oom.Miss true q547 → False) (q2525 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2523 (Oom.dot (Int.ofNat 1) q2497 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2523 Oom.dotZ)) → False) (q2526 : Oom.Miss true q1617)
     (q2527 : Oom.Miss true q1780) (q2528 : Oom.Miss true q387) (q2529 : Oom.Miss true q2082) (q2530 : Oom.Miss true q547) (q2531 : Oom.Miss true q2498) (q2532 : Oom.Miss true q2165) => have q2534 := (fun (q2533 : Oom.Miss true q2524) =>
     q2521 q2526 q2527 q2528 q2529 q2533 q2530 :); have q2542 := (fun (q2535 : Oom.Holds true q2524) => have q2540 := (Oom.fuse_pos _ _ _ _ _ _ q2539 rfl rfl rfl false _ q2531 q2535 :); (q2525 q2540 (@Oom.fuse_pos _ _ _ _ q2524 q2165
     (@Oom.fuse_both _ _ _ _ _ q760 (@Oom.fuse_cancel _ _ _ _ q760 q760 q2225 q2523 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2532 q2535) :) :);
     (Oom.pivot _ _ q2534 q2542 :)
   let q2545 := peak fun (i : Fin q3) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun
     (s : (Fin q3 × Fin f.b → Prop) × (Fin f.b → Fin f.b) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => f.b * i.val) q25
   let q2546 := Oom.L q2545
   let q2547 := Oom.dot (Int.ofNat 1) q2523 Oom.dotZ
   let q2548 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2546 q2547)
   have q2559 := Oom.fuse_right _ _ _ _ _ _ q2189 q2523 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2560 := Oom.fuse_cancel _ _ _ _ _ _ q2559 q2546 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2561 := Oom.fuse_both _ _ _ _ _ _ q2560 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2564 := fun (q2544 : Oom.Miss false q2548 → False) (q2549 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q387 → Oom.Miss true q2082 → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
     (Int.ofNat 1) q2546 q760)) → Oom.Miss true q547 → False) (q2550 : Oom.Miss true q1617) (q2551 : Oom.Miss true q1780) (q2552 : Oom.Miss true q387) (q2553 : Oom.Miss true q2082) (q2554 : Oom.Miss true q2524)
     (q2555 : Oom.Miss true q547) => have q2557 := (fun (q2556 : Oom.Miss false q2548) => q2544 q2556 :); have q2563 := (fun (q2558 : Oom.Holds false q2548) => have q2562 := (Oom.fuse_pos _ _ _ _ _ _ q2561 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2554 q2558 :); (q2549 q2550 q2551 q2552 q2553 q2562 q2555 :) :); (Oom.pivot _ _ q2557 q2563 :)
   have q2574 := fun (q2565 : Fin q3) => have q2567 := (Nat.le_trans (Nat.le_of_lt (@Oom.fin_lt q3 q2565)) (Nat.le_refl q3) :); have q2568 := (fun
     (q2566 : (Fin q3 × Fin f.b → Prop) × (Fin f.b → Fin f.b) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => Oom.Push.mul _ _ _ _ (Nat.le_refl f.b) q2567 :);
     have q2569 := (Oom.Push.add _ _ _ _ (peak_le q2568) (Nat.le_refl 1) :); have q2570 := (@Eq.refl ℕ (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun
     (s : (Fin q3 × Fin f.b → Prop) × (Fin f.b → Fin f.b) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => f.b * q2565.val) + OfNat.ofNat (nat_lit 1))) :);
     have q2571 := (Oom.eq_le (span fun (s : (Fin q3 × Fin f.b → Prop) × (Fin f.b → Fin f.b) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) =>
     f.b * q2565.val) _ q2570 :); have q2572 := (Oom.Push.maxi _ _ _ _ (Nat.le_trans q2571 (Oom.Push.cLog _ _ q2569)) (Nat.le_refl q25) :); (Oom.Push.add _ _ _ _ (Nat.le_refl (0 + 0)) (Oom.Push.mul _ _ _ _ (Nat.le_refl 16) q2572) :)
   have q2575 := Oom.fuse_right _ _ _ _ _ _ q74 q2523 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q2576 := Oom.L (0 + 0 + q2522)
   have q2577 := Oom.fuse_left _ _ _ _ _ _ q2575 q2576 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2578 := Oom.fuse_cancel _ _ _ _ _ _ q2577 q2546 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2579 := Oom.fuse_both _ _ _ _ _ _ q2578 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2580 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + q2522))
   have q2581 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2576 q2547))) _ _ (And.right (And.right q2580)) (@Oom.FM.Forward.trivialImp _) (@Oom.FM.Forward.constImp _ _ q1665)
   have q2582 := Oom.fuse_cancel _ _ _ _ _ _ q83 q2523 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2583 := Oom.fuse_cancel _ _ _ _ _ _ q2582 q2576 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2584 := Oom.fuse_both _ _ _ _ _ _ q2583 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2585 := Oom.fuse_pos _ _ _ _ _ _ q2584 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2581)
   have q2586 := Oom.fuse_neg _ _ _ _ _ _ q2579 rfl rfl rfl false false q2585
   have q2587 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2546 (Oom.dot (Int.ofNat 1) q2576 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q2574)) q2586
   let q2589 := Oom.L (q756 * q2545)
   let q2590 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2589 q546)
   have q2601 := Oom.fuse_left _ _ _ _ _ _ q1323 q757 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2602 := Oom.fuse_left _ _ _ _ _ _ q2601 q2546 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2603 := Oom.fuse_cancel _ _ _ _ _ _ q2602 q2589 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2604 := Oom.fuse_both _ _ _ _ _ _ q2603 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2608 := fun (q2588 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q387 → Oom.Miss true q2082 → Oom.Miss true q2590 → False) (q2591 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2589
     (Oom.dot (Int.ofNat 1) q2546 (Oom.dot (Int.ofNat 1) q757 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2589 Oom.dotZ)) → False) (q2592 : Oom.Miss true q1617) (q2593 : Oom.Miss true q1780)
     (q2594 : Oom.Miss true q387) (q2595 : Oom.Miss true q2082) (q2596 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2546 q760))) (q2597 : Oom.Miss true q547) => have q2599 := (fun (q2598 : Oom.Miss true q2590) =>
     q2588 q2592 q2593 q2594 q2595 q2598 :); have q2607 := (fun (q2600 : Oom.Holds true q2590) => have q2605 := (Oom.fuse_pos _ _ _ _ _ _ q2604 rfl rfl rfl false _ q2596 q2600 :); (q2591 q2605 (@Oom.fuse_pos _ _ _ _ q2590 q547
     (@Oom.fuse_both _ _ _ _ _ q546 (@Oom.fuse_cancel _ _ _ _ q546 q546 q1323 q2589 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2597 q2600) :) :);
     (Oom.pivot _ _ q2599 q2607 :)
   let q2610 := Oom.L q27
   let q2611 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2610 (Oom.dot (Int.ofNat 1) q2589 Oom.dotZ))
   have q2621 := Oom.fuse_right _ _ _ _ _ _ q1057 q2589 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2622 := Oom.fuse_cancel _ _ _ _ _ _ q2621 q2610 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2623 := Oom.fuse_both _ _ _ _ _ _ q2622 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2626 := fun (q2609 : Oom.Miss false q2611 → False) (q2612 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q387 → Oom.Miss true q2082 → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
     (Int.ofNat 1) q2610 q546)) → False) (q2613 : Oom.Miss true q1617) (q2614 : Oom.Miss true q1780) (q2615 : Oom.Miss true q387) (q2616 : Oom.Miss true q2082) (q2617 : Oom.Miss true q2590) => have q2619 := (fun
     (q2618 : Oom.Miss false q2611) => q2609 q2618 :); have q2625 := (fun (q2620 : Oom.Holds false q2611) => have q2624 := (Oom.fuse_pos _ _ _ _ _ _ q2623 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2617 q2620 :);
     (q2612 q2613 q2614 q2615 q2616 q2624 :) :); (Oom.pivot _ _ q2619 q2625 :)
   have q2627 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q27))
   have q2628 := Oom.fuse_right _ _ _ _ _ _ q74 q2589 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q2629 := Oom.L q26
   have q2630 := Oom.fuse_left _ _ _ _ _ _ q2628 q2629 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2631 := Oom.fuse_cancel _ _ _ _ _ _ q2630 q2610 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2632 := Oom.fuse_both _ _ _ _ _ _ q2631 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2633 := Oom.fuse_cancel _ _ _ _ _ _ q83 q2589 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2634 := Oom.fuse_cancel _ _ _ _ _ _ q2633 (@Oom.L (@Finset.sum (Fin q3) ℕ _ (@Finset.univ (Fin q3) (Fintype.ofFinite (Fin q3))) (fun (i : Fin q3) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max
     (span fun (s : (Fin q3 × Fin f.b → Prop) × (Fin f.b → Fin f.b) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => f.b * i.val) q25))) (Int.ofNat 1)
     (Int.negSucc 0) rfl
   have q2635 := Oom.fuse_both _ _ _ _ _ _ q2634 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2636 := @Oom.sum_bound (Fin q3) (Fintype.ofFinite (Fin q3)) (fun (i : Fin q3) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun
     (s : (Fin q3 × Fin f.b → Prop) × (Fin f.b → Fin f.b) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => f.b * i.val) q25)
   have q2637 := Oom.FM.Forward.toHolds _ (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin q3) ℕ _ (@Finset.univ (Fin q3) (Fintype.ofFinite (Fin q3))) (fun (i : Fin q3) => OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun
     (s : (Fin q3 × Fin f.b → Prop) × (Fin f.b → Fin f.b) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => f.b * i.val) q25))) (Oom.dot (Int.ofNat 1) q2589 Oom.dotZ)))
     (Oom.Laws.L_leRow _ _ q2636)
   have q2638 := Oom.fuse_pos _ _ _ _ _ _ q2635 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2637
   have q2639 := Oom.fuse_left _ _ _ _ _ _ q2628 (@Oom.L (@Finset.sum (Fin q3) ℕ _ (@Finset.univ (Fin q3) (Fintype.ofFinite (Fin q3))) (fun (i : Fin q3) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max
     (span fun (s : (Fin q3 × Fin f.b → Prop) × (Fin f.b → Fin f.b) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => f.b * i.val) q25))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2640 := Oom.fuse_cancel _ _ _ _ _ _ q2639 q2629 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2641 := Oom.fuse_both _ _ _ _ _ _ q2640 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2642 := Oom.fuse_neg _ _ _ _ _ _ q2641 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2638
   have q2643 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) q2629 (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Fin q3) ℕ _ (@Finset.univ (Fin q3) (Fintype.ofFinite (Fin q3))) (fun
     (i : Fin q3) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 16) * max (span fun
     (s : (Fin q3 × Fin f.b → Prop) × (Fin f.b → Fin f.b) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin f.w → Bool) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => f.b * i.val) q25))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow q26 _
     (@Oom.eq_le q26 _ rfl)) q2642
   have q2644 := Oom.fuse_cancel _ _ _ _ _ _ q2633 q2629 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2645 := Oom.fuse_both _ _ _ _ _ _ q2644 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2646 := Oom.fuse_pos _ _ _ _ _ _ q2645 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2643)
   have q2647 := Oom.fuse_neg _ _ _ _ _ _ q2632 rfl rfl rfl false false q2646
   have q2648 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2610 (Oom.dot (Int.ofNat 1) q2629 Oom.dotZ)))) _ _ (And.right q2627) q2647 (@Oom.FM.Forward.constImp _ _ q1660)
   let q2650 := Oom.L q28
   let q2651 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2650 q546)
   have q2661 := Oom.fuse_left _ _ _ _ _ _ q1323 q2079 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2662 := Oom.fuse_cancel _ _ _ _ _ _ q2661 q2650 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2663 := Oom.fuse_both _ _ _ _ _ _ q2662 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2665 := Oom.fuse_left _ _ _ _ _ _ q1323 q2610 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2666 := Oom.fuse_cancel _ _ _ _ _ _ q2665 q2650 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2667 := Oom.fuse_both _ _ _ _ _ _ q2666 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2670 := fun (q2649 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q2651 → Oom.Miss true q387 → False) (q2652 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2650 (Oom.dot
     (Int.ofNat 1) q2079 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2650 (Oom.dot (Int.ofNat 1) q2610 Oom.dotZ))) → False) (q2653 : Oom.Miss true q1617) (q2654 : Oom.Miss true q1780)
     (q2655 : Oom.Miss true q387) (q2656 : Oom.Miss true q2082) (q2657 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2610 q546))) => have q2659 := (fun (q2658 : Oom.Miss true q2651) =>
     q2649 q2653 q2654 q2658 q2655 :); have q2669 := (fun (q2660 : Oom.Holds true q2651) => have q2664 := (Oom.fuse_pos _ _ _ _ _ _ q2663 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2656 q2660 :);
     have q2668 := (Oom.fuse_pos _ _ _ _ _ _ q2667 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2657 q2660 :); (q2652 q2664 q2668 :) :); (Oom.pivot _ _ q2659 q2669 :)
   let q2672 := Oom.L q29
   let q2673 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2672 (Oom.dot (Int.ofNat 1) q2650 Oom.dotZ))
   let q2675 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2672 q546)
   have q2683 := Oom.fuse_right _ _ _ _ _ _ q1057 q2650 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2684 := Oom.fuse_cancel _ _ _ _ _ _ q2683 q2672 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2685 := Oom.fuse_both _ _ _ _ _ _ q2684 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q2688 := fun (q2671 : Oom.Miss false q2673 → False) (q2674 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q2675 → Oom.Miss true q387 → False) (q2676 : Oom.Miss true q1617) (q2677 : Oom.Miss true q1780)
     (q2678 : Oom.Miss true q2651) (q2679 : Oom.Miss true q387) => have q2681 := (fun (q2680 : Oom.Miss false q2673) => q2671 q2680 :); have q2687 := (fun (q2682 : Oom.Holds false q2673) => have q2686 := (Oom.fuse_pos _ _ _ _ _ _ q2685
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2678 q2682 :); (q2674 q2676 q2677 q2686 q2679 :) :); (Oom.pivot _ _ q2681 q2687 :)
   have q2689 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q29))
   have q2690 := Oom.FM.Forward.lift2 (Oom.Miss false q2673) _ _ (And.right q2689) (@Oom.FM.Forward.trivialImp _) (@Oom.FM.Forward.constImp _ _ q1660)
   let q2692 := Oom.L q30
   let q2693 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2692 (Oom.dot (Int.ofNat 1) q542 (Oom.dot (Int.ofNat 104) q160 (Oom.dot (Int.ofNat 10000) q107 q39))))
   have q2702 := Oom.fuse_both _ _ _ _ _ _ q875 q107 (Int.negSucc 19999) (Int.ofNat 10000) (Int.negSucc 9999) rfl
   have q2703 := Oom.fuse_cancel _ _ _ _ _ _ q2702 q160 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q2704 := Oom.fuse_cancel _ _ _ _ _ _ q2703 q542 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2705 := Oom.fuse_cancel _ _ _ _ _ _ q2704 q2692 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2706 := Oom.fuse_both _ _ _ _ _ _ q2705 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
   have q2709 := fun (q2691 : Oom.Miss false q2693 → False) (q2694 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q2675 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2692 q546)) → False)
     (q2695 : Oom.Miss true q1617) (q2696 : Oom.Miss true q1780) (q2697 : Oom.Miss true q2675) (q2698 : Oom.Miss true q387) => have q2700 := (fun (q2699 : Oom.Miss false q2693) => q2691 q2699 :); have q2708 := (fun
     (q2701 : Oom.Holds false q2693) => have q2707 := (Oom.fuse_pos _ _ _ _ _ _ q2706 rfl rfl rfl true _ q2698 q2701 :); (q2694 q2695 q2696 q2697 q2707 :) :); (Oom.pivot _ _ q2700 q2708 :)
   let q2711 := Oom.L (c.S ^ shield 10000)
   let q2712 := Oom.L (Focus.hop f)
   have q2715 := fun (q2710 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2692 (Oom.dot (Int.ofNat 1) q2711 (Oom.dot (Int.ofNat 1) q2712 Oom.dotZ))))) (q2713 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q2692 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q30)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2692 _ _ _ (@Oom.Order.step _ _ q2712 q2711 _ _ rfl) rfl) q2710) q2713
   have q2716 := Oom.fuse_right _ _ _ _ _ _ q904 q107 (Int.ofNat 10000) (Int.negSucc 9999) rfl
   have q2717 := Oom.fuse_right _ _ _ _ _ _ q2716 q160 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q2718 := Oom.fuse_right _ _ _ _ _ _ q2717 q542 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2719 := Oom.fuse_left _ _ _ _ _ _ q2718 q2712 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2720 := Oom.fuse_left _ _ _ _ _ _ q2719 q2711 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2721 := Oom.fuse_cancel _ _ _ _ _ _ q2720 q2692 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2722 := Oom.fuse_both _ _ _ _ _ _ q2721 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2723 := Oom.fuse_cancel _ _ _ _ _ _ q569 q107 (Int.negSucc 9999) (Int.ofNat 10000) rfl
   have q2724 := Oom.fuse_left _ _ _ _ _ _ q2723 q160 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q2725 := Oom.fuse_left _ _ _ _ _ _ q2724 q542 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2726 := Oom.fuse_left _ _ _ _ _ _ q2725 q2712 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2727 := Oom.fuse_cancel _ _ _ _ _ _ q2726 q2711 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2728 := Oom.fuse_both _ _ _ _ _ _ q2727 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2729 := Oom.fuse_cancel _ _ _ _ _ _ q875 q160 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q2730 := Oom.fuse_cancel _ _ _ _ _ _ q2729 q542 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2731 := Oom.fuse_cancel _ _ _ _ _ _ q2730 q2712 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2732 := Oom.fuse_both _ _ _ _ _ _ q2731 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2733 := Oom.eq_le (Focus.hop f) _ (@Eq.refl ℕ (f.b * f.w))
   let q2734 := Oom.L (f.b * f.w)
   have q2735 := Oom.fuse_right _ _ _ _ _ _ q904 q160 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q2736 := Oom.fuse_right _ _ _ _ _ _ q2735 q542 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2737 := Oom.fuse_left _ _ _ _ _ _ q2736 q2734 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2738 := Oom.fuse_cancel _ _ _ _ _ _ q2737 q2712 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2739 := Oom.fuse_both _ _ _ _ _ _ q2738 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q2742 := Oom.dot (Int.negSucc 0) q2734 Oom.dotZ
   have q2743 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (f.b * f.w))
   have q2745 := fun (q2740 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2734 (Oom.dot (Int.ofNat 1) q1952 (Oom.dot (Int.ofNat 1) q979 Oom.dotZ))))) (q2741 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU q2742)) => And.left q2743 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2734 _ _ _ (@Oom.Order.step _ _ q979 q1952 _ _ rfl) rfl) q2740) q2741
   have q2746 := Oom.fuse_left _ _ _ _ _ _ q2735 q979 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2747 := Oom.fuse_right _ _ _ _ _ _ q2746 q542 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2748 := Oom.fuse_left _ _ _ _ _ _ q2747 q1952 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2749 := Oom.fuse_cancel _ _ _ _ _ _ q2748 q2734 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2750 := Oom.fuse_both _ _ _ _ _ _ q2749 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2751 := Oom.fuse_cancel _ _ _ _ _ _ q569 q160 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q2752 := Oom.fuse_left _ _ _ _ _ _ q2751 q979 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2753 := Oom.fuse_cancel _ _ _ _ _ _ q2752 q542 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2754 := Oom.fuse_cancel _ _ _ _ _ _ q2753 q1952 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2755 := Oom.fuse_both _ _ _ _ _ _ q2754 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2756 := Oom.fuse_pos _ _ _ _ _ _ q2755 rfl rfl rfl true _ q986 (Oom.FM.Forward.toHolds _ _ q1957)
   have q2757 := Oom.fuse_neg _ _ _ _ _ _ q2750 rfl rfl rfl false false q2756
   have q2758 := Oom.fuse_left _ _ _ _ _ _ q1920 (Oom.V q38) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2759 := Oom.fuse_right _ _ _ _ _ _ q2758 q54 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
   have q2760 := Oom.fuse_cancel _ _ _ _ _ _ q2759 q107 (Int.negSucc 103999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2761 := Oom.fuse_both _ _ _ _ _ _ q2760 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2762 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q2763 := Oom.fuse_left _ _ _ _ _ _ q2762 (Oom.V q38) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2764 := Oom.fuse_cancel _ _ _ _ _ _ q2763 q54 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2765 := Oom.fuse_both _ _ _ _ _ _ q2764 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q1926
   have q2766 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q2767 := Oom.fuse_cancel _ _ _ _ _ _ q2766 (Oom.V q38) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2768 := Oom.fuse_both _ _ _ _ _ _ q2767 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 0) q1926
   have q2769 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q38)
   have q2770 := Oom.fuse_pos _ _ _ _ _ _ q2768 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2769
   have q2771 := Oom.fuse_pos _ _ _ _ _ _ q2765 rfl rfl rfl true _ q2770 q829
   have q2772 := Oom.fuse_pos _ _ _ _ _ _ q2761 rfl rfl rfl true _ q2771 q1854
   have q2773 := Oom.fuse_right _ _ _ _ _ _ q504 q107 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
   have q2774 := Oom.fuse_cancel _ _ _ _ _ _ q2773 q160 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q2775 := Oom.fuse_both _ _ _ _ _ _ q2774 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2776 := Oom.fuse_pos _ _ _ _ _ _ q2775 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2772 q1856
   have q2777 := Oom.fuse_left _ _ _ _ _ _ q569 q160 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q2778 := Oom.fuse_cancel _ _ _ _ _ _ q2777 q542 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2779 := Oom.fuse_both _ _ _ _ _ _ q2778 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2780 := Oom.fuse_pos _ _ _ _ _ _ q2779 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2776 q1945
   have q2781 := Oom.fuse_cancel _ _ _ _ _ _ q2736 q2734 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2782 := Oom.fuse_both _ _ _ _ _ _ q2781 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2783 := Oom.fuse_neg _ _ _ _ _ _ q2782 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2780
   have q2784 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2745 q2757 q2783)
   have q2785 := Oom.fuse_cancel _ _ _ _ _ _ q2730 q2734 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2786 := Oom.fuse_both _ _ _ _ _ _ q2785 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2787 := Oom.fuse_pos _ _ _ _ _ _ q2786 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2784
   have q2788 := Oom.fuse_neg _ _ _ _ _ _ q2739 rfl rfl rfl false false q2787
   have q2789 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2712 (Oom.dot (Int.ofNat 1) q2734 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2733) q2788
   have q2790 := Oom.fuse_pos _ _ _ _ _ _ q2732 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2789)
   have q2791 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.S ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
   have q2792 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
   have q2793 := Oom.fuse_right _ _ _ _ _ _ q2792 q107 (Int.ofNat 10000) (Int.negSucc 0) rfl
   have q2794 := Oom.fuse_left _ _ _ _ _ _ q2793 (Oom.L c.S) (Int.ofNat 10000) (Int.ofNat 1) rfl
   have q2795 := Oom.fuse_cancel _ _ _ _ _ _ q2794 q2711 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2796 := Oom.fuse_both _ _ _ _ _ _ q2795 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2797 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.S_eq c))
   have q2798 := Oom.fuse_right _ _ _ _ _ _ q74 q107 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2799 := Oom.fuse_left _ _ _ _ _ _ q2798 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2800 := Oom.fuse_cancel _ _ _ _ _ _ q2799 (Oom.L c.S) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2801 := Oom.fuse_both _ _ _ _ _ _ q2800 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2802 := Oom.fuse_cancel _ _ _ _ _ _ q83 q107 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2803 := Oom.fuse_cancel _ _ _ _ _ _ q2802 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2804 := Oom.fuse_both _ _ _ _ _ _ q2803 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2805 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS :))
   have q2806 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dS)) (Oom.dot (Int.ofNat 1) q107 Oom.dotZ)) :) q2805
   have q2807 := Oom.fuse_pos _ _ _ _ _ _ q2804 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2806
   have q2808 := Oom.fuse_neg _ _ _ _ _ _ q2801 rfl rfl rfl false false q2807
   have q2809 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.S) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dS)) Oom.dotZ))) :) _ q2797 q2808
   have q2810 := Oom.fuse_cancel _ _ _ _ _ _ q2802 (Oom.L c.S) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2811 := Oom.fuse_both _ _ _ _ _ _ q2810 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2812 := Oom.fuse_pos _ _ _ _ _ _ q2811 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2809)
   have q2813 := Oom.fuse_neg _ _ _ _ _ _ q2796 rfl rfl rfl false false q2812
   have q2814 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q2815 := Oom.fuse_cancel _ _ _ _ _ _ q2814 q54 (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2816 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q2817 := Oom.fuse_both _ _ _ _ _ _ q2815 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q2816
   have q2818 := Oom.fuse_pos _ _ _ _ _ _ q2817 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q829
   have q2819 := Oom.fuse_both _ _ _ _ _ _ q413 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2820 := Oom.fuse_pos _ _ _ _ _ _ q2819 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2818 q1854
   have q2821 := Oom.fuse_right _ _ _ _ _ _ q74 q107 (Int.ofNat 10000) (Int.negSucc 9999) rfl
   have q2822 := Oom.fuse_cancel _ _ _ _ _ _ q2821 q2711 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2823 := Oom.fuse_both _ _ _ _ _ _ q2822 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2824 := Oom.fuse_neg _ _ _ _ _ _ q2823 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2820
   have q2825 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2711 (Oom.dot (Int.ofNat 10000) (Oom.L c.S) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2711 Oom.dotZ))) _ q2791 q2813 q2824
   have q2826 := Oom.fuse_pos _ _ _ _ _ _ q2728 rfl rfl rfl true _ q2790 (Oom.FM.Forward.toHolds _ _ q2825)
   have q2827 := Oom.fuse_neg _ _ _ _ _ _ q2722 rfl rfl rfl false false q2826
   have q2828 := Oom.fuse_left _ _ _ _ _ _ q569 q107 (Int.negSucc 9999) (Int.negSucc 9999) rfl
   have q2829 := Oom.fuse_left _ _ _ _ _ _ q2828 q160 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q2830 := Oom.fuse_cancel _ _ _ _ _ _ q2829 q542 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2831 := Oom.fuse_both _ _ _ _ _ _ q2830 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2832 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000010000) (Int.ofNat 1)
   have q2833 := Oom.fuse_left _ _ _ _ _ _ q2832 (Oom.V q38) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2834 := Oom.fuse_right _ _ _ _ _ _ q2833 q54 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000009999999999999999999999999999999999999999) rfl
   have q2835 := Oom.fuse_cancel _ _ _ _ _ _ q2834 q107 (Int.negSucc 104000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2836 := Oom.fuse_both _ _ _ _ _ _ q2835 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2837 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000010000000000000000000000000000000000000000) (Int.ofNat 1)
   have q2838 := Oom.fuse_left _ _ _ _ _ _ q2837 (Oom.V q38) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2839 := Oom.fuse_cancel _ _ _ _ _ _ q2838 q54 (Int.negSucc 104000000000000009999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2840 := @Eq.refl ℤ (Int.negSucc 104000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q2841 := Oom.fuse_both _ _ _ _ _ _ q2839 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000) q2840
   have q2842 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000010000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q2843 := Oom.fuse_cancel _ _ _ _ _ _ q2842 (Oom.V q38) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2844 := Oom.fuse_both _ _ _ _ _ _ q2843 Oom.dotU (Int.negSucc 104000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 0) q2840
   have q2845 := Oom.fuse_pos _ _ _ _ _ _ q2844 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2769
   have q2846 := Oom.fuse_pos _ _ _ _ _ _ q2841 rfl rfl rfl true _ q2845 q829
   have q2847 := Oom.fuse_pos _ _ _ _ _ _ q2836 rfl rfl rfl true _ q2846 q1854
   have q2848 := Oom.fuse_both _ _ _ _ _ _ q504 q107 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000009999) rfl
   have q2849 := Oom.fuse_cancel _ _ _ _ _ _ q2848 q160 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q2850 := Oom.fuse_both _ _ _ _ _ _ q2849 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2851 := Oom.fuse_pos _ _ _ _ _ _ q2850 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2847 q1856
   have q2852 := Oom.fuse_pos _ _ _ _ _ _ q2831 rfl rfl rfl true _ q2851 q1945
   have q2853 := Oom.fuse_cancel _ _ _ _ _ _ q2718 q2692 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2854 := Oom.fuse_both _ _ _ _ _ _ q2853 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2855 := Oom.fuse_neg _ _ _ _ _ _ q2854 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2852
   let q2857 := Oom.L q31
   let q2858 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2857 q546)
   have q2867 := Oom.fuse_left _ _ _ _ _ _ q1323 q2672 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2868 := Oom.fuse_cancel _ _ _ _ _ _ q2867 q2857 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2869 := Oom.fuse_both _ _ _ _ _ _ q2868 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q2871 := Oom.fuse_left _ _ _ _ _ _ q1323 q2692 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2872 := Oom.fuse_cancel _ _ _ _ _ _ q2871 q2857 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2873 := Oom.fuse_both _ _ _ _ _ _ q2872 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q2876 := fun (q2856 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true q2858 → False) (q2859 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2857 (Oom.dot
     (Int.ofNat 1) q2672 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2857 (Oom.dot (Int.ofNat 1) q2692 Oom.dotZ))) → False) (q2860 : Oom.Miss true q1617) (q2861 : Oom.Miss true q1780)
     (q2862 : Oom.Miss true q2675) (q2863 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2692 q546))) => have q2865 := (fun (q2864 : Oom.Miss true q2858) => q2856 q2860 q2861 q2864 :); have q2875 := (fun
     (q2866 : Oom.Holds true q2858) => have q2870 := (Oom.fuse_pos _ _ _ _ _ _ q2869 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2862 q2866 :); have q2874 := (Oom.fuse_pos _ _ _ _ _ _ q2873 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2863 q2866 :); (q2859 q2870 q2874 :) :); (Oom.pivot _ _ q2865 q2875 :)
   let q2878 := Oom.L q33
   let q2879 := Oom.dot (Int.ofNat 1) q2857 Oom.dotZ
   let q2880 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2878 q2879)
   have q2888 := Oom.fuse_right _ _ _ _ _ _ q1057 q2857 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2889 := Oom.fuse_cancel _ _ _ _ _ _ q2888 q2878 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2890 := Oom.fuse_both _ _ _ _ _ _ q2889 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q2893 := fun (q2877 : Oom.Miss false q2880 → False) (q2881 : Oom.Miss true q1617 → Oom.Miss true q1780 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2878 q546)) → False) (q2882 : Oom.Miss true q1617)
     (q2883 : Oom.Miss true q1780) (q2884 : Oom.Miss true q2858) => have q2886 := (fun (q2885 : Oom.Miss false q2880) => q2877 q2885 :); have q2892 := (fun (q2887 : Oom.Holds false q2880) => have q2891 := (Oom.fuse_pos _ _ _ _ _ _ q2890
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2884 q2887 :); (q2881 q2882 q2883 q2891 :) :); (Oom.pivot _ _ q2886 q2892 :)
   have q2894 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q33))
   have q2895 := Oom.fuse_right _ _ _ _ _ _ q74 q2857 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q2896 := Oom.L q32
   have q2897 := Oom.fuse_left _ _ _ _ _ _ q2895 q2896 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2898 := Oom.fuse_cancel _ _ _ _ _ _ q2897 q2878 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2899 := Oom.fuse_both _ _ _ _ _ _ q2898 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2900 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q32))
   have q2901 := @Eq.refl ℕ (@Finset.sum Unit ℕ _ (@Finset.univ Unit (Fintype.ofFinite Unit)) (fun i => 0))
   have q2902 := Oom.eq_le (tally fun (i : Unit) => OfNat.ofNat (nat_lit 0)) _ q2901
   have q2903 := @Oom.sum_bound Unit (Fintype.ofFinite Unit) (fun i => 0)
   have q2904 := @Eq.refl ℕ (Nat.card Unit * peak fun (i : Unit) => OfNat.ofNat (nat_lit 0))
   have q2905 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q2904))
   have q2907 := Oom.Laws.L_leRow _ _ (peak_le (fun (q2906 : Unit) => Nat.le_refl 0))
   have q2908 := Oom.fuse_cancel _ _ _ _ _ _ q1652 (Oom.L (peak fun (i : Unit) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2909 := Oom.fuse_both _ _ _ _ _ _ q2908 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2910 := Oom.fuse_neg _ _ _ _ _ _ q2909 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1657
   have q2911 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Unit) => OfNat.ofNat (nat_lit 0))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat
     (nat_lit 0))) Oom.dotZ)))) _ q2907 q2910
   have q2912 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L (peak fun (i : Unit) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2913 := Oom.fuse_both _ _ _ _ _ _ q2912 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2914 := Oom.fuse_pos _ _ _ _ _ _ q2913 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2911)
   have q2915 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (Nat.card Unit * peak fun (i : Unit) => OfNat.ofNat (nat_lit 0))) Oom.dotZ))) _ q2914
   have q2916 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.negSucc (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (Nat.card Unit * peak fun (i : Unit) => OfNat.ofNat (nat_lit 0))) Oom.dotZ))) _ _ q2905
     (@Oom.FM.Forward.trivialImp _) q2915
   have q2917 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L (Nat.card Unit * peak fun (i : Unit) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2918 := Oom.fuse_both _ _ _ _ _ _ q2917 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2919 := Oom.fuse_pos _ _ _ _ _ _ q2918 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2916)
   have q2920 := Oom.fuse_left _ _ _ _ _ _ q74 (Oom.L (Nat.card Unit * peak fun (i : Unit) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2921 := Oom.fuse_cancel _ _ _ _ _ _ q2920 (@Oom.L (@Finset.sum Unit ℕ _ (@Finset.univ Unit (Fintype.ofFinite Unit)) (fun i => 0))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2922 := Oom.fuse_both _ _ _ _ _ _ q2921 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2923 := Oom.fuse_neg _ _ _ _ _ _ q2922 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2919
   have q2924 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum Unit ℕ _ (@Finset.univ Unit (Fintype.ofFinite Unit)) (fun i => 0))) (Oom.dot (Int.ofNat (nat_lit 1))
     (Oom.L (Nat.card Unit * peak fun (i : Unit) => OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2903) q2923
   have q2925 := Oom.fuse_cancel _ _ _ _ _ _ q83 (@Oom.L (@Finset.sum Unit ℕ _ (@Finset.univ Unit (Fintype.ofFinite Unit)) (fun i => 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2926 := Oom.fuse_both _ _ _ _ _ _ q2925 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q2927 := Oom.fuse_pos _ _ _ _ _ _ q2926 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2924)
   have q2928 := Oom.fuse_left _ _ _ _ _ _ q74 (@Oom.L (@Finset.sum Unit ℕ _ (@Finset.univ Unit (Fintype.ofFinite Unit)) (fun i => 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2929 := Oom.fuse_cancel _ _ _ _ _ _ q2928 (Oom.L (tally fun (i : Unit) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2930 := Oom.fuse_both _ _ _ _ _ _ q2929 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2931 := Oom.fuse_neg _ _ _ _ _ _ q2930 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2927
   have q2932 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : Unit) => OfNat.ofNat (nat_lit 0))) (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum Unit ℕ _
     (@Finset.univ Unit (Fintype.ofFinite Unit)) (fun i => 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2902) q2931
   have q2933 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L (tally fun (i : Unit) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2934 := Oom.fuse_both _ _ _ _ _ _ q2933 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2935 := Oom.fuse_pos _ _ _ _ _ _ q2934 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2932)
   let q2936 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2896 q2879)
   have q2937 := Oom.FM.Forward.constImp (Oom.Miss false q2936) _ q2935
   have q2938 := Oom.FM.Forward.lift2 (Oom.Miss false q2936) _ _ (And.right q2900) (@Oom.FM.Forward.trivialImp _) q2937
   have q2939 := Oom.fuse_cancel _ _ _ _ _ _ q83 q2857 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2940 := Oom.fuse_cancel _ _ _ _ _ _ q2939 q2896 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2941 := Oom.fuse_both _ _ _ _ _ _ q2940 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2942 := Oom.fuse_pos _ _ _ _ _ _ q2941 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2938)
   have q2943 := Oom.fuse_neg _ _ _ _ _ _ q2899 rfl rfl rfl false false q2942
   have q2944 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2878 (Oom.dot (Int.ofNat 1) q2896 Oom.dotZ)))) _ _ (And.left q2894) q2943 (@Oom.FM.Forward.constImp _ _ q1660)
   let q2946 := Oom.L q34
   let q2947 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q2946 q546)
   have q2955 := Oom.fuse_left _ _ _ _ _ _ q1323 q1777 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2956 := Oom.fuse_cancel _ _ _ _ _ _ q2955 q2946 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2957 := Oom.fuse_both _ _ _ _ _ _ q2956 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q2959 := Oom.fuse_left _ _ _ _ _ _ q1323 q2878 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2960 := Oom.fuse_cancel _ _ _ _ _ _ q2959 q2946 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2961 := Oom.fuse_both _ _ _ _ _ _ q2960 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q2964 := fun (q2945 : Oom.Miss true q1617 → Oom.Miss true q2947 → False) (q2948 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2946 (Oom.dot (Int.ofNat 1) q1777 Oom.dotZ))) → Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2946 (Oom.dot (Int.ofNat 1) q2878 Oom.dotZ))) → False) (q2949 : Oom.Miss true q1617) (q2950 : Oom.Miss true q1780) (q2951 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) q2878 q546))) => have q2953 := (fun (q2952 : Oom.Miss true q2947) => q2945 q2949 q2952 :); have q2963 := (fun (q2954 : Oom.Holds true q2947) => have q2958 := (Oom.fuse_pos _ _ _ _ _ _ q2957 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2950 q2954 :); have q2962 := (Oom.fuse_pos _ _ _ _ _ _ q2961 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2951 q2954 :); (q2948 q2958 q2962 :) :);
     (Oom.pivot _ _ q2953 q2963 :)
   let q2966 := Oom.L q35
   let q2967 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2966 (Oom.dot (Int.ofNat 1) q2946 Oom.dotZ))
   have q2974 := Oom.fuse_right _ _ _ _ _ _ q1057 q2946 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2975 := Oom.fuse_cancel _ _ _ _ _ _ q2974 q2966 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2976 := Oom.fuse_both _ _ _ _ _ _ q2975 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2979 := fun (q2965 : Oom.Miss false q2967 → False) (q2968 : Oom.Miss true q1617 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q2966 q546)) → False) (q2969 : Oom.Miss true q1617)
     (q2970 : Oom.Miss true q2947) => have q2972 := (fun (q2971 : Oom.Miss false q2967) => q2965 q2971 :); have q2978 := (fun (q2973 : Oom.Holds false q2967) => have q2977 := (Oom.fuse_pos _ _ _ _ _ _ q2976 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2970 q2973 :); (q2968 q2969 q2977 :) :); (Oom.pivot _ _ q2972 q2978 :)
   have q2980 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q35))
   have q2981 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q13))
   have q2982 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q12))
   have q2983 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q11))
   have q2984 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q10))
   let q2985 := peak fun (i : Fin f.b) => q8 + OfNat.ofNat (nat_lit 0)
   have q2986 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q948 * q2985))
   have q2988 := peak_le (fun (q2987 : Fin f.b) => Nat.le_refl (q8 + 0))
   have q2989 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q8 + 0)))
   have q2990 := @Eq.refl ℕ (@Finset.sum (Fin q3) ℕ _ (@Finset.univ (Fin q3) (Fintype.ofFinite (Fin q3))) (fun i => 0))
   have q2991 := @Eq.refl ℕ (q756 * peak fun (i : Fin q3) => OfNat.ofNat (nat_lit 0))
   have q2992 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q2991))
   have q2994 := Oom.Laws.L_leRow _ _ (peak_le (fun (q2993 : Fin q3) => Nat.le_refl 0))
   have q2995 := Oom.fuse_cancel _ _ _ _ _ _ q1652 (Oom.L (peak fun (i : Fin q3) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2996 := Oom.fuse_both _ _ _ _ _ _ q2995 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2997 := Oom.fuse_neg _ _ _ _ _ _ q2996 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1657
   have q2998 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Fin q3) => OfNat.ofNat (nat_lit 0))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L
     (OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ q2994 q2997
   have q2999 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L (peak fun (i : Fin q3) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3000 := Oom.fuse_both _ _ _ _ _ _ q2999 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3001 := Oom.fuse_pos _ _ _ _ _ _ q3000 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2998)
   let q3002 := Oom.L (q756 * peak fun (i : Fin q3) => OfNat.ofNat (nat_lit 0))
   let q3003 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3002 Oom.dotZ)
   have q3004 := Oom.FM.Forward.constImp (Oom.Miss false q3003) _ q3001
   have q3005 := Oom.FM.Forward.lift2 (Oom.Miss false q3003) _ _ q2992 (@Oom.FM.Forward.trivialImp _) q3004
   have q3006 := Oom.fuse_cancel _ _ _ _ _ _ q83 q3002 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3007 := Oom.fuse_both _ _ _ _ _ _ q3006 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q3008 := Oom.fuse_pos _ _ _ _ _ _ q3007 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3005)
   have q3009 := Oom.fuse_left _ _ _ _ _ _ q74 q3002 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3010 := Oom.fuse_cancel _ _ _ _ _ _ q3009 (@Oom.L (@Finset.sum (Fin q3) ℕ _ (@Finset.univ (Fin q3) (Fintype.ofFinite (Fin q3))) (fun i => 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3011 := Oom.fuse_both _ _ _ _ _ _ q3010 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3012 := Oom.fuse_neg _ _ _ _ _ _ q3011 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3008
   have q3013 := @Oom.sum_bound (Fin q3) (Fintype.ofFinite (Fin q3)) (fun i => 0)
   have q3014 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin q3) ℕ _ (@Finset.univ (Fin q3) (Fintype.ofFinite (Fin q3))) (fun i => 0))) (Oom.dot
     (Int.ofNat 1) q3002 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q3013) q3012
   have q3015 := Oom.fuse_cancel _ _ _ _ _ _ q83 (@Oom.L (@Finset.sum (Fin q3) ℕ _ (@Finset.univ (Fin q3) (Fintype.ofFinite (Fin q3))) (fun i => 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3016 := Oom.fuse_both _ _ _ _ _ _ q3015 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q3017 := Oom.fuse_pos _ _ _ _ _ _ q3016 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3014)
   have q3018 := Oom.fuse_left _ _ _ _ _ _ q74 (@Oom.L (@Finset.sum (Fin q3) ℕ _ (@Finset.univ (Fin q3) (Fintype.ofFinite (Fin q3))) (fun i => 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3019 := Oom.fuse_cancel _ _ _ _ _ _ q3018 (Oom.L q8) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3020 := Oom.fuse_both _ _ _ _ _ _ q3019 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3021 := Oom.fuse_neg _ _ _ _ _ _ q3020 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3017
   have q3022 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L q8) (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Fin q3) ℕ _ (@Finset.univ (Fin q3) (Fintype.ofFinite (Fin q3)))
     (fun i => 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le q8 _ q2990)) q3021
   have q3023 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L q8) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3024 := Oom.fuse_both _ _ _ _ _ _ q3023 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3025 := Oom.fuse_pos _ _ _ _ _ _ q3024 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q3022)
   let q3026 := Oom.L (q8 + 0)
   have q3027 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3026 Oom.dotZ))) _ q3025
   have q3028 := Oom.fuse_cancel _ _ _ _ _ _ q1652 q3026 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3029 := Oom.fuse_both _ _ _ _ _ _ q3028 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3030 := Oom.fuse_neg _ _ _ _ _ _ q3029 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1657
   have q3031 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3026 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q2989) q3030 q3027
   have q3032 := Oom.fuse_cancel _ _ _ _ _ _ q83 q3026 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3033 := Oom.fuse_both _ _ _ _ _ _ q3032 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q3034 := Oom.fuse_pos _ _ _ _ _ _ q3033 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3031)
   have q3035 := Oom.fuse_left _ _ _ _ _ _ q74 q3026 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3036 := Oom.fuse_cancel _ _ _ _ _ _ q3035 (Oom.L q2985) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3037 := Oom.fuse_both _ _ _ _ _ _ q3036 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3038 := Oom.fuse_neg _ _ _ _ _ _ q3037 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3034
   have q3039 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2985) (Oom.dot (Int.ofNat 1) q3026 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2988) q3038
   have q3040 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.L q2985) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3041 := Oom.fuse_both _ _ _ _ _ _ q3040 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3042 := Oom.fuse_pos _ _ _ _ _ _ q3041 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q3039)
   let q3043 := Oom.L (q948 * q2985)
   let q3044 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3043 Oom.dotZ)
   have q3045 := Oom.FM.Forward.constImp (Oom.Miss false q3044) _ q3042
   have q3046 := Oom.FM.Forward.lift2 (Oom.Miss false q3044) _ _ (And.right (And.right q2986)) (@Oom.FM.Forward.trivialImp _) q3045
   have q3047 := Oom.fuse_cancel _ _ _ _ _ _ q83 q3043 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3048 := Oom.fuse_both _ _ _ _ _ _ q3047 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q3049 := Oom.fuse_pos _ _ _ _ _ _ q3048 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3046)
   have q3050 := Oom.fuse_left _ _ _ _ _ _ q74 q3043 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q3051 := @Oom.L (@Finset.sum (Fin f.b) ℕ _ (@Finset.univ (Fin f.b) (Fintype.ofFinite (Fin f.b))) (fun i => q8 + 0))
   have q3052 := Oom.fuse_cancel _ _ _ _ _ _ q3050 q3051 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3053 := Oom.fuse_both _ _ _ _ _ _ q3052 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3054 := Oom.fuse_neg _ _ _ _ _ _ q3053 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3049
   have q3055 := @Oom.sum_bound (Fin f.b) (Fintype.ofFinite (Fin f.b)) (fun i => q8 + 0)
   have q3056 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3051 (Oom.dot (Int.ofNat 1) q3043 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q3055) q3054
   have q3057 := Oom.fuse_cancel _ _ _ _ _ _ q83 q3051 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3058 := Oom.fuse_both _ _ _ _ _ _ q3057 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q3059 := Oom.fuse_pos _ _ _ _ _ _ q3058 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3056)
   have q3060 := Oom.fuse_left _ _ _ _ _ _ q74 q3051 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q3061 := Oom.L q9
   have q3062 := Oom.fuse_cancel _ _ _ _ _ _ q3060 q3061 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3063 := Oom.fuse_both _ _ _ _ _ _ q3062 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3064 := Oom.fuse_neg _ _ _ _ _ _ q3063 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3059
   have q3065 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3061 (Oom.dot (Int.ofNat 1) q3051 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q9 _ (@Oom.eq_le q9 _ rfl)) q3064
   have q3066 := Oom.fuse_cancel _ _ _ _ _ _ q83 q3061 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3067 := Oom.fuse_both _ _ _ _ _ _ q3066 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q3068 := Oom.fuse_pos _ _ _ _ _ _ q3067 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3065)
   have q3069 := Oom.fuse_left _ _ _ _ _ _ q74 q3061 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q3070 := Oom.L q10
   have q3071 := Oom.fuse_cancel _ _ _ _ _ _ q3069 q3070 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3072 := Oom.fuse_both _ _ _ _ _ _ q3071 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3073 := Oom.fuse_neg _ _ _ _ _ _ q3072 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3068
   have q3074 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3070 (Oom.dot (Int.ofNat 1) q3061 Oom.dotZ)))) _ _ (And.right q2984) q3073 (@Oom.FM.Forward.constImp _ _
     (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q3066 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl)
     (Oom.FM.Forward.toHolds _ _ q3065)))
   have q3075 := Oom.fuse_cancel _ _ _ _ _ _ q83 q3070 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3076 := Oom.fuse_both _ _ _ _ _ _ q3075 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q3077 := Oom.fuse_pos _ _ _ _ _ _ q3076 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3074)
   have q3078 := Oom.fuse_left _ _ _ _ _ _ q74 q3070 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q3079 := Oom.L q11
   have q3080 := Oom.fuse_cancel _ _ _ _ _ _ q3078 q3079 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3081 := Oom.fuse_both _ _ _ _ _ _ q3080 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3082 := Oom.fuse_neg _ _ _ _ _ _ q3081 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3077
   have q3083 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3079 (Oom.dot (Int.ofNat 1) q3070 Oom.dotZ)))) _ _ (And.right q2983) q3082 (@Oom.FM.Forward.constImp _ _ q1660)
   have q3084 := Oom.fuse_cancel _ _ _ _ _ _ q83 q3079 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3085 := Oom.fuse_both _ _ _ _ _ _ q3084 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3086 := Oom.fuse_pos _ _ _ _ _ _ q3085 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q3083)
   let q3087 := Oom.L q12
   have q3088 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3087 Oom.dotZ))) _ q3086
   have q3089 := Oom.fuse_cancel _ _ _ _ _ _ q1652 q3087 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3090 := Oom.fuse_both _ _ _ _ _ _ q3089 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3091 := Oom.fuse_neg _ _ _ _ _ _ q3090 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1657
   have q3092 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3087 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q2982) q3091 q3088
   have q3093 := Oom.fuse_cancel _ _ _ _ _ _ q83 q3087 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3094 := Oom.fuse_both _ _ _ _ _ _ q3093 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3095 := Oom.fuse_pos _ _ _ _ _ _ q3094 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q3092)
   let q3096 := Oom.L q13
   have q3097 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3096 Oom.dotZ))) _ q3095
   have q3098 := Oom.fuse_cancel _ _ _ _ _ _ q1652 q3096 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3099 := Oom.fuse_both _ _ _ _ _ _ q3098 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3100 := Oom.fuse_neg _ _ _ _ _ _ q3099 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1657
   have q3101 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3096 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q2981) q3100 q3097
   have q3102 := Oom.fuse_cancel _ _ _ _ _ _ q83 q3096 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3103 := Oom.fuse_both _ _ _ _ _ _ q3102 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3104 := Oom.fuse_pos _ _ _ _ _ _ q3103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q3101)
   have q3105 := Oom.FM.Forward.constImp (Oom.Miss false q2967) _ q3104
   have q3106 := Oom.FM.Forward.lift2 (Oom.Miss false q2967) _ _ (And.right q2980) (@Oom.FM.Forward.trivialImp _) q3105
   let q3108 := Oom.L q36
   let q3109 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3108 q546)
   have q3115 := Oom.fuse_left _ _ _ _ _ _ q1323 q1614 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3116 := Oom.fuse_cancel _ _ _ _ _ _ q3115 q3108 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3117 := Oom.fuse_both _ _ _ _ _ _ q3116 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3119 := Oom.fuse_left _ _ _ _ _ _ q1323 q2966 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3120 := Oom.fuse_cancel _ _ _ _ _ _ q3119 q3108 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3121 := Oom.fuse_both _ _ _ _ _ _ q3120 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3125 := fun (q3107 : Oom.Miss true q3109 → False) (q3110 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3108 (Oom.dot (Int.ofNat 1) q1614 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) q3108 (Oom.dot (Int.ofNat 1) q2966 Oom.dotZ))) → False) (q3111 : Oom.Miss true q1617) (q3112 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q2966 q546))) => have q3123 := (fun
     (q3114 : Oom.Holds true q3109) => have q3118 := (Oom.fuse_pos _ _ _ _ _ _ q3117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3111 q3114 :); have q3122 := (Oom.fuse_pos _ _ _ _ _ _ q3121 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3112 q3114 :); (q3110 q3118 q3122 :) :); (Oom.pivot _ _ (fun (q3113 : Oom.Miss true q3109) => q3107 q3113) q3123 :)
   let q3127 := Oom.L q2
   have q3130 := Oom.fuse_right _ _ _ _ _ _ q74 (Oom.V q38) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3131 := Oom.fuse_right _ _ _ _ _ _ q3130 q107 (Int.negSucc 19999) (Int.ofNat 20000) rfl
   have q3132 := Oom.fuse_right _ _ _ _ _ _ q3131 q160 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q3133 := Oom.fuse_right _ _ _ _ _ _ q3132 q542 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3134 := Oom.fuse_left _ _ _ _ _ _ q3133 q3127 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3135 := Oom.fuse_cancel _ _ _ _ _ _ q3134 q3108 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3136 := Oom.fuse_both _ _ _ _ _ _ q3135 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3137 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.V q38) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3138 := Oom.fuse_cancel _ _ _ _ _ _ q3137 q107 (Int.ofNat 20000) (Int.negSucc 19999) rfl
   have q3139 := Oom.fuse_cancel _ _ _ _ _ _ q3138 q160 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q3140 := Oom.fuse_cancel _ _ _ _ _ _ q3139 q542 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3141 := Oom.fuse_cancel _ _ _ _ _ _ q3140 q3127 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3142 := Oom.fuse_both _ _ _ _ _ _ q3141 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q3144 := Oom.L (c.S ^ shield 20000)
   have q3148 := fun (q3143 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3127 (Oom.dot (Int.negSucc 0) q3144 (Oom.dot (Int.negSucc 0) q2712 Oom.dotZ))))) (q3145 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q2712 Oom.dotZ))) (q3146 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3144 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q3127 _ _ _
     (@Oom.Order.step _ _ q2712 q3144 _ _ rfl) rfl) q3143) q3145 q3146
   have q3149 := Oom.fuse_left _ _ _ _ _ _ q3133 q2712 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3150 := Oom.fuse_left _ _ _ _ _ _ q3149 q3144 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3151 := Oom.fuse_cancel _ _ _ _ _ _ q3150 q3127 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3152 := Oom.fuse_both _ _ _ _ _ _ q3151 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3153 := Oom.fuse_cancel _ _ _ _ _ _ q225 q107 (Int.ofNat 20000) (Int.negSucc 19999) rfl
   have q3154 := Oom.fuse_left _ _ _ _ _ _ q3153 q160 (Int.ofNat 104) (Int.ofNat 104) rfl
   have q3155 := Oom.fuse_left _ _ _ _ _ _ q3154 q542 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3156 := Oom.fuse_left _ _ _ _ _ _ q3155 q2712 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3157 := Oom.fuse_cancel _ _ _ _ _ _ q3156 q3144 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3158 := Oom.fuse_both _ _ _ _ _ _ q3157 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3159 := Oom.fuse_cancel _ _ _ _ _ _ q3137 q160 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q3160 := Oom.fuse_cancel _ _ _ _ _ _ q3159 q542 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3161 := Oom.fuse_cancel _ _ _ _ _ _ q3160 q2712 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3162 := Oom.fuse_both _ _ _ _ _ _ q3161 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3164 := Oom.eq_le _ (Focus.hop f) (@Eq.refl ℕ (f.b * f.w))
   have q3166 := fun (q3163 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2712 q2742))) => Oom.Laws.L_leRow _ _ q3164 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q2734 q2712 _ q2742 rfl) q3163)
   have q3167 := Oom.fuse_right _ _ _ _ _ _ q3130 q160 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q3168 := Oom.fuse_right _ _ _ _ _ _ q3167 q542 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3169 := Oom.fuse_left _ _ _ _ _ _ q3168 q2734 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3170 := Oom.fuse_cancel _ _ _ _ _ _ q3169 q2712 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3171 := Oom.fuse_both _ _ _ _ _ _ q3170 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3176 := fun (q3172 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2734 (Oom.dot (Int.negSucc 0) q1952 (Oom.dot (Int.negSucc 0) q979 Oom.dotZ))))) (q3173 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q979 Oom.dotZ))) (q3174 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1952 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2734 _ _ _
     (@Oom.Order.step _ _ q979 q1952 _ _ rfl) rfl) q3172) q3173 q3174
   have q3177 := Oom.fuse_left _ _ _ _ _ _ q3167 q979 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3178 := Oom.fuse_right _ _ _ _ _ _ q3177 q542 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3179 := Oom.fuse_left _ _ _ _ _ _ q3178 q1952 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3180 := Oom.fuse_cancel _ _ _ _ _ _ q3179 q2734 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3181 := Oom.fuse_both _ _ _ _ _ _ q3180 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3182 := Oom.fuse_cancel _ _ _ _ _ _ q225 q160 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q3183 := Oom.fuse_left _ _ _ _ _ _ q3182 q979 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3184 := Oom.fuse_cancel _ _ _ _ _ _ q3183 q542 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3185 := Oom.fuse_cancel _ _ _ _ _ _ q3184 q1952 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3186 := Oom.fuse_both _ _ _ _ _ _ q3185 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3189 := fun (q3187 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q979 (Oom.dot (Int.negSucc 0) q966 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.b_eq c f)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q966 q979 _ _ rfl) q3187)
   have q3190 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ f.d :))
   have q3192 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.binary c f))
   have q3194 := fun (q3191 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V f.d) q42))) => Oom.Laws.V_le _ _ q3192 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ q42 rfl) q3191)
   have q3195 := Oom.fuse_cancel _ _ _ _ _ _ q3137 (Oom.V f.d) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3196 := Oom.fuse_both _ _ _ _ _ _ q3195 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3197 := Oom.fuse_pos _ _ _ _ _ _ q3196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3194)
   have q3198 := Oom.fuse_left _ _ _ _ _ _ q3130 (Oom.V f.d) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3199 := Oom.fuse_cancel _ _ _ _ _ _ q3198 q966 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3200 := Oom.fuse_both _ _ _ _ _ _ q3199 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3201 := Oom.fuse_neg _ _ _ _ _ _ q3200 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3197
   have q3202 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q966 (Oom.dot (Int.negSucc 0) (Oom.V f.d) Oom.dotZ)))) _ q3190 q3201
   have q3203 := Oom.fuse_cancel _ _ _ _ _ _ q3137 q966 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3204 := Oom.fuse_both _ _ _ _ _ _ q3203 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3205 := Oom.fuse_pos _ _ _ _ _ _ q3204 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3202)
   have q3206 := Oom.fuse_left _ _ _ _ _ _ q3130 q966 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3207 := Oom.fuse_cancel _ _ _ _ _ _ q3206 q979 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3208 := Oom.fuse_both _ _ _ _ _ _ q3207 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3209 := Oom.fuse_neg _ _ _ _ _ _ q3208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3205
   have q3210 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3189 q3209)
   have q3211 := Oom.fuse_cancel _ _ _ _ _ _ q3137 q979 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3212 := Oom.fuse_both _ _ _ _ _ _ q3211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3213 := Oom.fuse_pos _ _ _ _ _ _ q3212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3210
   have q3216 := fun (q3214 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1952 q1886))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@Focus.w_eq c f))) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q1883 q1952 _ q1886 rfl) q3214)
   have q3217 := Oom.fuse_right _ _ _ _ _ _ q74 q160 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q3218 := Oom.fuse_right _ _ _ _ _ _ q3217 q542 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3219 := Oom.fuse_left _ _ _ _ _ _ q3218 q1883 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3220 := Oom.fuse_cancel _ _ _ _ _ _ q3219 q1952 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3221 := Oom.fuse_both _ _ _ _ _ _ q3220 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3222 := Oom.fuse_cancel _ _ _ _ _ _ q83 q160 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q3223 := Oom.fuse_cancel _ _ _ _ _ _ q3222 q542 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3224 := Oom.fuse_cancel _ _ _ _ _ _ q3223 q1883 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3225 := Oom.fuse_both _ _ _ _ _ _ q3224 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3230 := fun (q3226 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1883 (Oom.dot (Int.negSucc 0) q1884 (Oom.dot (Int.negSucc 0) q635 Oom.dotZ))))) (q3227 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q635 Oom.dotZ))) (q3228 : Oom.Miss false q1937) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1883 _ _ _ (@Oom.Order.step _ _ q635 q1884 _ _ rfl) rfl) q3226) q3227 q3228
   have q3231 := Oom.fuse_left _ _ _ _ _ _ q3218 q635 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3232 := Oom.fuse_left _ _ _ _ _ _ q3231 q1884 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3233 := Oom.fuse_cancel _ _ _ _ _ _ q3232 q1883 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3234 := Oom.fuse_both _ _ _ _ _ _ q3233 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3235 := Oom.fuse_left _ _ _ _ _ _ q3222 q542 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3236 := Oom.fuse_left _ _ _ _ _ _ q3235 q635 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3237 := Oom.fuse_cancel _ _ _ _ _ _ q3236 q1884 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3238 := Oom.fuse_both _ _ _ _ _ _ q3237 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3241 := fun (q3239 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q635 (Oom.dot (Int.negSucc 0) (Oom.L q38) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q3192 (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ q635 _ _ rfl) q3239)
   have q3242 := Oom.fuse_right _ _ _ _ _ _ q74 q542 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3243 := Oom.fuse_left _ _ _ _ _ _ q3242 (Oom.L q38) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3244 := Oom.fuse_cancel _ _ _ _ _ _ q3243 q635 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3245 := Oom.fuse_both _ _ _ _ _ _ q3244 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3246 := Oom.fuse_cancel _ _ _ _ _ _ q83 q542 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3247 := Oom.fuse_cancel _ _ _ _ _ _ q3246 (Oom.L q38) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3248 := Oom.fuse_both _ _ _ _ _ _ q3247 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3249 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q38) q669)) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q38))
   have q3250 := Oom.fuse_pos _ _ _ _ _ _ q3248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3249
   have q3251 := Oom.fuse_neg _ _ _ _ _ _ q3245 rfl rfl rfl false false q3250
   have q3252 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3241 q3251)
   have q3253 := Oom.fuse_cancel _ _ _ _ _ _ q3246 q635 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3254 := Oom.fuse_both _ _ _ _ _ _ q3253 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3255 := Oom.fuse_pos _ _ _ _ _ _ q3254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3252
   have q3256 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ shield 104 :)) _ (shield_eq 104) (@Eq.refl Bool true)
   have q3257 := Oom.fuse_right _ _ _ _ _ _ q1898 q160 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q3258 := Oom.fuse_left _ _ _ _ _ _ q3257 q604 (Int.negSucc 103) (Int.negSucc 0) rfl
   have q3259 := Oom.fuse_cancel _ _ _ _ _ _ q3258 q1884 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3260 := Oom.fuse_both _ _ _ _ _ _ q3259 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3261 := Oom.fuse_neg _ _ _ _ _ _ q3260 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ q605 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q627 q604 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ q605 (Oom.FM.Forward.lift1 _ _ q622 q633)))
   have q3262 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1884 (Oom.dot (Int.negSucc 103) q604 Oom.dotZ)))) _ q3256 q3261
   have q3263 := Oom.fuse_pos _ _ _ _ _ _ q3238 rfl rfl rfl true _ q3255 (Oom.FM.Forward.toHolds _ _ q3262)
   have q3264 := Oom.fuse_neg _ _ _ _ _ _ q3234 rfl rfl rfl false false q3263
   have q3265 := Oom.fuse_right _ _ _ _ _ _ q83 q542 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3266 := Oom.fuse_cancel _ _ _ _ _ _ q3265 q635 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3267 := Oom.fuse_both _ _ _ _ _ _ q3266 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3268 := Oom.fuse_both _ _ _ _ _ _ q657 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3269 := Oom.fuse_pos _ _ _ _ _ _ q3268 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1945
   have q3270 := Oom.fuse_pos _ _ _ _ _ _ q3267 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3269 q3252
   let q3271 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1883 (Oom.dot (Int.negSucc 0) q542 (Oom.dot (Int.negSucc 103) q160 Oom.dotZ)))
   have q3272 := Oom.FM.Forward.constImp (Oom.Miss false q3271) _ q3270
   have q3273 := Oom.fuse_right _ _ _ _ _ _ q83 q160 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q3274 := Oom.fuse_cancel _ _ _ _ _ _ q3273 q1884 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3275 := Oom.fuse_both _ _ _ _ _ _ q3274 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3276 := Oom.fuse_pos _ _ _ _ _ _ q1927 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q829
   have q3277 := Oom.fuse_pos _ _ _ _ _ _ q1923 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3276 q1854
   have q3278 := Oom.fuse_pos _ _ _ _ _ _ q1932 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3277 q1856
   have q3279 := Oom.fuse_pos _ _ _ _ _ _ q3275 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3278 (Oom.FM.Forward.toHolds _ _ q3262)
   have q3280 := Oom.FM.Forward.constImp (Oom.Miss false q3271) _ q3279
   have q3281 := Oom.FM.Forward.lift3 _ _ _ _ q3230 q3264 q3272 q3280
   have q3282 := Oom.fuse_pos _ _ _ _ _ _ q3225 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3281)
   have q3283 := Oom.fuse_neg _ _ _ _ _ _ q3221 rfl rfl rfl false false q3282
   have q3284 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3216 q3283)
   have q3285 := Oom.fuse_pos _ _ _ _ _ _ q3186 rfl rfl rfl true _ q3213 q3284
   have q3286 := Oom.fuse_neg _ _ _ _ _ _ q3181 rfl rfl rfl false false q3285
   let q3287 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2734 (Oom.dot (Int.negSucc 0) q542 (Oom.dot (Int.negSucc 103) q160 q42)))
   have q3288 := Oom.fuse_cancel _ _ _ _ _ _ q1320 q979 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3289 := Oom.fuse_both _ _ _ _ _ _ q3288 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3290 := Oom.fuse_both _ _ _ _ _ _ q875 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3291 := Oom.fuse_pos _ _ _ _ _ _ q3290 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q2769
   have q3292 := Oom.fuse_pos _ _ _ _ _ _ q3289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3291 q3210
   have q3293 := Oom.FM.Forward.constImp (Oom.Miss false q3287) _ q3292
   have q3294 := Oom.fuse_right _ _ _ _ _ _ q3273 q542 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3295 := Oom.fuse_cancel _ _ _ _ _ _ q3294 q1952 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3296 := Oom.fuse_both _ _ _ _ _ _ q3295 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3297 := Oom.fuse_pos _ _ _ _ _ _ q1944 rfl rfl rfl false _ q3278 q1945
   have q3298 := Oom.fuse_pos _ _ _ _ _ _ q3296 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3297 q3284
   have q3299 := Oom.FM.Forward.constImp (Oom.Miss false q3287) _ q3298
   have q3300 := Oom.FM.Forward.lift3 _ _ _ _ q3176 q3286 q3293 q3299
   have q3301 := Oom.fuse_cancel _ _ _ _ _ _ q3160 q2734 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3302 := Oom.fuse_both _ _ _ _ _ _ q3301 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3303 := Oom.fuse_pos _ _ _ _ _ _ q3302 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3300)
   have q3304 := Oom.fuse_neg _ _ _ _ _ _ q3171 rfl rfl rfl false false q3303
   have q3305 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3166 q3304)
   have q3306 := Oom.fuse_pos _ _ _ _ _ _ q3162 rfl rfl rfl true _ Oom.miss_zero q3305
   have q3307 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.S ^ shield 20000 :)) _ (shield_eq 20000) (@Eq.refl Bool true)
   have q3308 := Oom.fuse_right _ _ _ _ _ _ q811 q107 (Int.negSucc 19999) (Int.ofNat 1) rfl
   have q3309 := Oom.fuse_left _ _ _ _ _ _ q3308 (Oom.L c.S) (Int.negSucc 19999) (Int.negSucc 0) rfl
   have q3310 := Oom.fuse_cancel _ _ _ _ _ _ q3309 q3144 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3311 := Oom.fuse_both _ _ _ _ _ _ q3310 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3314 := fun (q3312 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.S) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dS)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
     (Scale.S_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q3312)
   have q3315 := Oom.fuse_right _ _ _ _ _ _ q74 q107 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3316 := Oom.fuse_left _ _ _ _ _ _ q3315 (Oom.L (2 ^ c.dS) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3317 := Oom.fuse_cancel _ _ _ _ _ _ q3316 (Oom.L c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3318 := Oom.fuse_both _ _ _ _ _ _ q3317 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3319 := Oom.fuse_cancel _ _ _ _ _ _ q83 q107 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3320 := Oom.fuse_cancel _ _ _ _ _ _ q3319 (Oom.L (2 ^ c.dS) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3321 := Oom.fuse_both _ _ _ _ _ _ q3320 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3322 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dS :))
   have q3323 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dS)) (Oom.dot (Int.negSucc 0) q107 Oom.dotZ)) :) q3322
   have q3324 := Oom.fuse_pos _ _ _ _ _ _ q3321 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3323
   have q3325 := Oom.fuse_neg _ _ _ _ _ _ q3318 rfl rfl rfl false false q3324
   have q3326 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3314 q3325)
   have q3327 := Oom.fuse_cancel _ _ _ _ _ _ q3319 (Oom.L c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3328 := Oom.fuse_both _ _ _ _ _ _ q3327 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3329 := Oom.fuse_pos _ _ _ _ _ _ q3328 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3326
   have q3330 := Oom.fuse_neg _ _ _ _ _ _ q3311 rfl rfl rfl false false q3329
   have q3331 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3144 (Oom.dot (Int.negSucc 19999) (Oom.L c.S) Oom.dotZ)))) _ q3307 q3330
   have q3332 := Oom.fuse_pos _ _ _ _ _ _ q3158 rfl rfl rfl true _ q3306 (Oom.FM.Forward.toHolds _ _ q3331)
   have q3333 := Oom.fuse_neg _ _ _ _ _ _ q3152 rfl rfl rfl false false q3332
   have q3334 := Oom.fuse_right _ _ _ _ _ _ q1320 q160 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q3335 := Oom.fuse_right _ _ _ _ _ _ q3334 q542 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3336 := Oom.fuse_cancel _ _ _ _ _ _ q3335 q2712 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3337 := Oom.fuse_both _ _ _ _ _ _ q3336 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3338 := Oom.fuse_pos _ _ _ _ _ _ q2768 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q2769
   have q3339 := Oom.fuse_pos _ _ _ _ _ _ q2765 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3338 q829
   have q3340 := Oom.fuse_pos _ _ _ _ _ _ q2761 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3339 q1854
   have q3341 := Oom.fuse_pos _ _ _ _ _ _ q2775 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3340 q1856
   have q3342 := Oom.fuse_pos _ _ _ _ _ _ q2779 rfl rfl rfl false _ q3341 q1945
   have q3343 := Oom.fuse_pos _ _ _ _ _ _ q3337 rfl rfl rfl false _ q3342 q3305
   let q3344 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3127 q546)
   have q3345 := Oom.FM.Forward.constImp (Oom.Miss false q3344) _ q3343
   have q3346 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000000000000000000000000) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q3347 := Oom.fuse_cancel _ _ _ _ _ _ q3346 q54 (Int.negSucc 19999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3348 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q3349 := Oom.fuse_both _ _ _ _ _ _ q3347 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q3348
   have q3350 := Oom.fuse_pos _ _ _ _ _ _ q3349 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q829
   have q3351 := Oom.fuse_right _ _ _ _ _ _ q929 q54 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 19999999999999999999999999999999999999999) rfl
   have q3352 := Oom.fuse_cancel _ _ _ _ _ _ q3351 q107 (Int.negSucc 19999) (Int.ofNat 1) rfl
   have q3353 := Oom.fuse_both _ _ _ _ _ _ q3352 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3354 := Oom.fuse_pos _ _ _ _ _ _ q3353 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3350 q1854
   have q3355 := Oom.fuse_right _ _ _ _ _ _ q83 q107 (Int.negSucc 19999) (Int.negSucc 19999) rfl
   have q3356 := Oom.fuse_cancel _ _ _ _ _ _ q3355 q3144 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3357 := Oom.fuse_both _ _ _ _ _ _ q3356 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3358 := Oom.fuse_pos _ _ _ _ _ _ q3357 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3354 (Oom.FM.Forward.toHolds _ _ q3331)
   have q3359 := Oom.FM.Forward.constImp (Oom.Miss false q3344) _ q3358
   have q3360 := Oom.FM.Forward.lift3 _ _ _ _ q3148 q3333 q3345 q3359
   have q3361 := Oom.fuse_pos _ _ _ _ _ _ q3142 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3360)
   have q3362 := Oom.fuse_neg _ _ _ _ _ _ q3136 rfl rfl rfl true true q3361
   have q3363 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q36))
   have q3365 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q34))
   have q3367 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q31))
   have q3370 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q28))
   have q3375 := fun (q3372 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2589 (Oom.dot (Int.ofNat 1) q2546 (Oom.dot (Int.ofNat 1) q757 Oom.dotZ))))) (q3373 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q2589 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q756 q2545 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2589 _ _ _ (@Oom.Order.step _ _ q757 q2546 _ _ rfl) rfl) q3372) q3373
   have q3380 := fun (q3377 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2523 (Oom.dot (Int.ofNat 1) q2497 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ))))) (q3378 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2523 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q2522)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2523 _ _ _
     (@Oom.Order.step _ _ _ q2497 _ _ rfl) rfl) q3377) q3378
   have q3383 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q2413 + 1)))
   have q3387 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q2290 + 1)))
   have q3390 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 f.b + Nat.clog 2 q3))
   have q3395 := fun (q3392 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2054 (Oom.dot (Int.ofNat 1) q2028 q1585)))) (q3393 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2054 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q851 q2027 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2054 _ _ _ (@Oom.Order.step _ _ q852 q2028 _ q1585 rfl) rfl) q3392) q3393
   have q3397 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q2027))
   have q3402 := fun (q3399 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1747 (Oom.dot (Int.ofNat 1) q1716 (Oom.dot (Int.ofNat 1) q1669 Oom.dotZ))))) (q3400 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1747 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q18)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1747 _ _ _ (@Oom.Order.step _ _ q1669 q1716 _ _ rfl) rfl) q3399) q3400
   have q3404 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q17))
   have q3409 := fun (q3406 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1582 (Oom.dot (Int.ofNat 1) q1551 q1585)))) (q3407 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1582 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q851 q1550 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1582 _ _ _ (@Oom.Order.step _ _ q852 q1551 _ q1585 rfl) rfl) q3406) q3407
   have q3411 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1550))
   have q3414 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1366))
   have q3416 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (width (Fin q3) + q1259))
   have q3426 := fun (q1 : Nat.lt q2 q36) => have q3129 := (fun (q3126 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3108 (Oom.dot (Int.negSucc 0) q3127 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q3127 q3108 _ _ rfl) q3126) :); have q3364 := (Oom.combine _ _ _ q3125 (Oom.FM.Forward.lift1 _ _ q3129 q3362) q3363 :); have q3366 := (Oom.combine _ _ _ q2964
     (Oom.combine _ _ _ q2979 q3106 q3364) q3365 :); have q3368 := (Oom.combine _ _ _ q2876 (Oom.combine _ _ _ q2893 q2944 q3366) q3367 :); have q3369 := (Oom.combine _ _ _ q2709 (Oom.FM.Forward.lift2 _ _ _ q2715 q2827 q2855) q3368 :);
     have q3371 := (Oom.combine _ _ _ q2670 (Oom.combine _ _ _ q2688 q2690 q3369) q3370 :); have q3376 := (Oom.combine _ _ _ q2608 (Oom.combine _ _ _ q2626 q2648 q3371) q3375 :); have q3381 := (Oom.combine _ _ _ q2543
     (Oom.combine _ _ _ q2564 q2587 q3376) q3380 :); have q3382 := (Oom.combine _ _ _ q2520 q3381 (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q2496)) :); have q3384 := (Oom.combine _ _ _ q2461 (Oom.combine _ _ _ q2483 q2494 q3382) q3383 :);
     have q3385 := (Oom.combine _ _ _ q2437 q3384 (@Oom.Laws.L_max_up _ _ q2413 rfl) :); have q3386 := (Oom.combine _ _ _ q2373 (@Oom.Laws.L_leRow q2349 _ (@Oom.C.add q2239 _)) (Oom.combine _ _ _ q2399 q2411 q3385) :);
     have q3388 := (Oom.combine _ _ _ q2318 (Oom.combine _ _ _ q2347 q3386 q3387) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q2290)) :); have q3389 := (Oom.combine _ _ _ q2264 (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ q3))
     (Oom.combine _ _ _ q2283 q2288 q3388) :); have q3391 := (Oom.combine _ _ _ q2204 q2205 (Oom.combine _ _ _ q2237 q3389 (And.left q3390)) :); have q3396 := (Oom.combine _ _ _ q2077 (Oom.combine _ _ _ q2102 q2162 q3391) q3395 :);
     have q3398 := (Oom.combine _ _ _ q1831 q2025 (Oom.combine _ _ _ q2052 q3396 q3397) :); have q3403 := (Oom.combine _ _ _ q1775 (Oom.combine _ _ _ q1801 q1803 q3398) q3402 :); have q3405 := (Oom.combine _ _ _ q1693 q1714
     (Oom.combine _ _ _ q1745 q3403 q3404) :); have q3410 := (Oom.combine _ _ _ q1612 (Oom.combine _ _ _ q1639 q1667 q3405) q3409 :); have q3412 := (Oom.combine _ _ _ q1536 q1548 (Oom.combine _ _ _ q1580 q3410 q3411) :);
     have q3413 := (Oom.combine _ _ _ q1458 q1463 (Oom.combine _ _ _ q1502 (And.left q1503) q3412) :); have q3415 := (Oom.combine _ _ _ q1397 (Oom.combine _ _ _ q1426 q1431 q3413) q3414 :); have q3417 := (Oom.combine _ _ _ q1334
     (Oom.combine _ _ _ q1363 q1364 q3415) (And.left q3416) :); have q3418 := (Oom.combine _ _ _ q1239 q1257 (Oom.combine _ _ _ q1286 q1296 q3417) :); have q3419 := (Oom.combine _ _ _ q1065 q1170 (Oom.combine _ _ _ q1199 q1209 q3418) :);
     have q3420 := (Oom.combine _ _ _ q898 (Oom.FM.Forward.lift2 _ _ _ q903 q1023 q1032) q3419 :); have q3421 := (Oom.combine _ _ _ q753 q754 (Oom.combine _ _ _ q803 q848 q3420) :); have q3422 := (Oom.combine _ _ _ q602 q664
     (Oom.combine _ _ _ q708 q721 q3421) :); have q3423 := (Oom.combine _ _ _ q540 (Oom.FM.Forward.lift1 _ _ q178 q188) q3422 :); have q3424 := (Oom.combine _ _ _ q462 (Oom.FM.Forward.lift1 _ _ q126 q158) q3423 :);
     have q3425 := (Oom.combine _ _ _ q384 (Oom.FM.Forward.lift1 _ _ q73 q105) q3424 :); (Oom.combine _ _ _ q52 q313 q3425 :)
   exact Nat.le_of_not_gt q3426)

lemma uses_sparse (tag : Slot f → Slot f) (S R : Words f) (a : Map f) :
    f.b * uses (sparse f want tag S R a) ≤ 2 * f.b + pop want := by
  simp only [sparse, letter, uses_concat, uses_unit, uses_post]
  rw [mul_add, mul_one]
  have := pop_active (count c) (pop want) f.b
  omega

lemma prep_eq (S : Words f) (p) :
    prepared f want S (route f want p) = S p :=
  congrArg S ((route f want).symm_apply_apply p)

lemma packed (p) (h : want p) :
    active (pop want) f.b (route f want p).1 := by
  have le : (linear f (route f want p)).val < pop want := by
    simpa [route] using (compact_lt want p).mpr h
  exact lt_of_le_of_lt (Nat.le_add_left ..) le

variable (tag : Perm f)

def back : Equiv.Perm (Address f) :=
  Equiv.prodCongr (Equiv.refl _) tag

def destination : Equiv.Perm (Address f) :=
  (back f tag).trans (route f want)

lemma pass_sparse (S R : Words f) (a : Map f)
    (off : ∀ p, ¬want (back f tag p) → S (back f tag p) = R p) :
    Pass (sparse f want tag S R a) ↔
      a = destination f want tag ∧ ∀ p, S (back f tag p) = R p := by
  simp only [sparse, pass_concat, pass_unit, good_letter, tag.bijective, true_and]
  have auth : (∀ i, (fun j => target f want (j, tag i)) = (fun j => a (j, i))) ↔
      a = destination f want tag :=
    ⟨fun h => funext (fun p => (congrFun (h p.2) p.1).symm), by rintro rfl; exact fun _ => rfl⟩
  rw [auth]
  apply and_congr_right
  rintro rfl
  rw [pass_post]
  · simp only [destination, Equiv.trans_apply, prep_eq]
  · intro p dead
    rw [destination, Equiv.trans_apply, prep_eq]
    apply off
    exact fun hp => dead (packed f want _ hp)

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Mail
