-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Line
public import OAI.NumberTheory.HeckeWeil.Flats.FeedbackSpec

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

variable (c : Scale)

/-- High bits at start. -/
def hi := 20 * c.dp

/-- Block index bits. -/
def block := ⌜2000⌝ * c.dp

/-- Low bits. -/
def lo := c.dH - hi c - block c

/-- Low lane. -/
abbrev Stripe := Vec (lo c)

/-- Index within block. -/
abbrev Block := Vec (block c)

/-- Initial row lane. -/
abbrev First := Lane (hi c) (lo c)

/-- Letter width in bits. -/
def L := 2 ^ block c

lemma card_vector (n) : Nat.card (Vec n) = 2 ^ n := by
  rw [Nat.card_eq_fintype_card, card_vec]

namespace Seed

/-- Linear split of prepared lane. -/
def split : c.Lane ≃+ First c × Block c :=
  let e : Fin c.dH ≃ (Fin (hi c) ⊕ Fin (lo c)) ⊕ Fin (block c) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_sum]; (set_option backward.isDefEq.respectTransparency false in
                                                                               let q2 := hi c + lo c + block c
                                                                               have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                               have q4 := Oom.fuse_right _ _ _ _ _ _ q3 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                               let q5 := Oom.V c.dH
                                                                               have q6 := Oom.fuse_left _ _ _ _ _ _ q4 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               let q7 := Oom.V q2
                                                                               have q8 := Oom.fuse_cancel _ _ _ _ _ _ q6 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q9 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                               have q10 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                               have q11 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                               have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                               have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q14 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
                                                                               have q15 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q18 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                               have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q20 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                                               have q21 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) (Oom.dot (Int.ofNat 10)
                                                                                 (Oom.V c.dJ) Oom.dotZ))) q20
                                                                               have q22 := Oom.fuse_pos _ _ _ _ _ _ q19 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q21
                                                                               have q23 := Oom.fuse_neg _ _ _ _ _ _ q17 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q22
                                                                               have q24 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 (Oom.dot (Int.ofNat 1) (Oom.V
                                                                                 (10 * c.dJ)) Oom.dotZ)))) _ q14 q23
                                                                               have q25 := Oom.fuse_pos _ _ _ _ _ _ q13 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q24)
                                                                               have q26 := Oom.fuse_neg _ _ _ _ _ _ q9 rfl rfl rfl false false q25
                                                                               have q27 := Oom.fuse_right _ _ _ _ _ _ q3 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                               let q28 := Oom.V (block c)
                                                                               have q29 := Oom.fuse_left _ _ _ _ _ _ q27 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               let q30 := Oom.V (hi c + lo c)
                                                                               have q31 := Oom.fuse_left _ _ _ _ _ _ q29 q30 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 q7 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q34 := Oom.fuse_right _ _ _ _ _ _ q10 (Oom.V c.dp) (Int.ofNat 2000) (Int.ofNat 2000) rfl
                                                                               have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                               have q36 := Oom.fuse_left _ _ _ _ _ _ q35 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q30 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q40 := Oom.eq_le _ (block c) (@Eq.refl ℕ (shield 2000 * c.dp))
                                                                               have q42 := fun (q39 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q28 (Oom.dot (Int.negSucc 0) (Oom.V
                                                                                 (shield 2000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ q40 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q28 _ _ rfl) q39)
                                                                               have q43 := Oom.fuse_right _ _ _ _ _ _ q3 (Oom.V c.dp) (Int.negSucc 1999) (Int.ofNat 2000) rfl
                                                                               have q44 := Oom.fuse_left _ _ _ _ _ _ q43 (Oom.V (shield 2000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q28 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q47 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V c.dp) (Int.ofNat 2000) (Int.negSucc 1999) rfl
                                                                               have q48 := Oom.fuse_cancel _ _ _ _ _ _ q47 (Oom.V (shield 2000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q50 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 2000 * c.dp)) _ (shield_eq 2000)
                                                                               have q51 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 2000 * c.dp)) (Oom.dot (Int.negSucc 1999)
                                                                                 (Oom.V c.dp) Oom.dotZ))) q50
                                                                               have q52 := Oom.fuse_pos _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q51
                                                                               have q53 := Oom.fuse_neg _ _ _ _ _ _ q46 rfl rfl rfl false false q52
                                                                               have q54 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q42 q53)
                                                                               have q55 := Oom.fuse_cancel _ _ _ _ _ _ q47 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q57 := Oom.fuse_pos _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q54
                                                                               let q59 := Oom.V (lo c)
                                                                               let q60 := Oom.V (hi c)
                                                                               have q62 := fun (q58 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q30 (Oom.dot (Int.negSucc 0) q59 (Oom.dot
                                                                                 (Int.negSucc 0) q60 Oom.dotZ))))) => Oom.Laws.V_add_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q30 _ _ _
                                                                                 (@Oom.Order.step _ _ q60 q59 _ _ rfl) rfl) q58)
                                                                               have q63 := Oom.fuse_right _ _ _ _ _ _ q3 (Oom.V c.dp) (Int.ofNat 2000) (Int.negSucc 1999) rfl
                                                                               have q64 := Oom.fuse_right _ _ _ _ _ _ q63 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                               have q65 := Oom.fuse_left _ _ _ _ _ _ q64 q60 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q66 := Oom.fuse_left _ _ _ _ _ _ q65 q59 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                               have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 q30 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q69 := Oom.fuse_both _ _ _ _ _ _ q10 (Oom.V c.dp) (Int.negSucc 1999) (Int.ofNat 2020) (Int.ofNat 20) rfl
                                                                               have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                               have q71 := Oom.fuse_left _ _ _ _ _ _ q70 q60 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q72 := Oom.fuse_cancel _ _ _ _ _ _ q71 q59 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q76 := fun (q74 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q60 (Oom.dot (Int.negSucc 0) (Oom.V (20 * c.dp)) Oom.dotZ)))) =>
                                                                                 Oom.Laws.V_le _ _ (Oom.eq_le _ (hi c) (@Eq.refl ℕ (20 * c.dp))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q60 _ _ rfl) q74)
                                                                               have q77 := Oom.fuse_right _ _ _ _ _ _ q3 (Oom.V c.dp) (Int.negSucc 19) (Int.ofNat 20) rfl
                                                                               have q78 := Oom.fuse_left _ _ _ _ _ _ q77 (Oom.V (20 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 q60 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q81 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V c.dp) (Int.ofNat 20) (Int.negSucc 19) rfl
                                                                               have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 (Oom.V (20 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q84 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (20 * c.dp)) _ (@Eq.refl ℕ 20)
                                                                               have q85 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (20 * c.dp)) (Oom.dot (Int.negSucc 19)
                                                                                 (Oom.V c.dp) Oom.dotZ))) q84
                                                                               have q86 := Oom.fuse_pos _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q85
                                                                               have q87 := Oom.fuse_neg _ _ _ _ _ _ q80 rfl rfl rfl false false q86
                                                                               have q88 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q76 q87)
                                                                               have q89 := Oom.fuse_cancel _ _ _ _ _ _ q81 q60 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q91 := Oom.fuse_pos _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q88
                                                                               let q93 := Oom.V (c.dH - hi c - block c)
                                                                               let q94 := Oom.dot (Int.negSucc 0) q93 Oom.dotZ
                                                                               have q96 := fun (q92 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q59 q94))) => Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl)
                                                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q93 q59 _ q94 rfl) q92)
                                                                               have q97 := Oom.fuse_right _ _ _ _ _ _ q3 (Oom.V c.dp) (Int.ofNat 2020) (Int.negSucc 2019) rfl
                                                                               have q98 := Oom.fuse_right _ _ _ _ _ _ q97 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                               have q99 := Oom.fuse_left _ _ _ _ _ _ q98 q93 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 q59 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q102 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V c.dp) (Int.negSucc 2019) (Int.ofNat 2020) rfl
                                                                               have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                               have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 q93 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               let q106 := Oom.V (c.dH - hi c)
                                                                               have q107 := Oom.fuse_left _ _ _ _ _ _ q98 q28 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q108 := Oom.fuse_left _ _ _ _ _ _ q107 q106 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                               have q109 := Oom.fuse_cancel _ _ _ _ _ _ q108 q93 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q111 := Oom.fuse_both _ _ _ _ _ _ q10 (Oom.V c.dp) (Int.negSucc 2019) (Int.ofNat 20) (Int.negSucc 1999) rfl
                                                                               have q112 := Oom.fuse_cancel _ _ _ _ _ _ q111 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                               have q113 := Oom.fuse_left _ _ _ _ _ _ q112 q28 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q106 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q116 := Oom.eq_le (block c) _ (@Eq.refl ℕ (shield 2000 * c.dp))
                                                                               have q117 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V c.dp) (Int.negSucc 1999) (Int.ofNat 2000) rfl
                                                                               have q118 := Oom.fuse_cancel _ _ _ _ _ _ q117 (Oom.V (shield 2000 * c.dp)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                               have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q120 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (shield 2000 * c.dp)) _ (shield_eq 2000)
                                                                               have q121 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 2000 * c.dp)) (Oom.dot (Int.ofNat 2000)
                                                                                 (Oom.V c.dp) Oom.dotZ))) q120
                                                                               have q122 := Oom.fuse_pos _ _ _ _ _ _ q119 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q121
                                                                               have q123 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.V (shield 2000 * c.dp)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q126 := Oom.fuse_neg _ _ _ _ _ _ q125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q122
                                                                               have q127 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q28 (Oom.dot (Int.ofNat 1) (Oom.V
                                                                                 (shield 2000 * c.dp)) Oom.dotZ)))) _ (Oom.Laws.V_le _ _ q116) q126
                                                                               have q128 := Oom.fuse_cancel _ _ _ _ _ _ q117 q28 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                               have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q130 := Oom.fuse_pos _ _ _ _ _ _ q129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q127)
                                                                               have q133 := fun (q131 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q106 (Oom.dot (Int.ofNat 1) q60 (Oom.dot
                                                                                 (Int.negSucc 0) q5 Oom.dotZ))))) => Oom.Laws.V_sub_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q106 _ _ _
                                                                                 (@Oom.Order.step _ _ q5 q60 _ _ rfl) rfl) q131)
                                                                               have q134 := Oom.fuse_right _ _ _ _ _ _ q3 (Oom.V c.dp) (Int.ofNat 20) (Int.negSucc 19) rfl
                                                                               have q135 := Oom.fuse_right _ _ _ _ _ _ q134 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                               have q136 := Oom.fuse_left _ _ _ _ _ _ q135 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q137 := Oom.fuse_left _ _ _ _ _ _ q136 q60 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                               have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 q106 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q140 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V c.dp) (Int.negSucc 19) (Int.ofNat 20) rfl
                                                                               have q141 := Oom.fuse_left _ _ _ _ _ _ q140 (Oom.V c.dJ) (Int.ofNat 10) (Int.ofNat 10) rfl
                                                                               have q142 := Oom.fuse_left _ _ _ _ _ _ q141 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q143 := Oom.fuse_cancel _ _ _ _ _ _ q142 q60 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q147 := fun (q145 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) Oom.dotZ)))) =>
                                                                                 Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q5 _ _ rfl) q145)
                                                                               have q148 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                               have q149 := Oom.fuse_cancel _ _ _ _ _ _ q148 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q150 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q151 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                                               have q152 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (10 * c.dJ)) (Oom.dot (Int.negSucc 9)
                                                                                 (Oom.V c.dJ) Oom.dotZ))) q151
                                                                               have q153 := Oom.fuse_pos _ _ _ _ _ _ q150 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q152
                                                                               have q154 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q157 := Oom.fuse_neg _ _ _ _ _ _ q156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q153
                                                                               have q158 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q147 q157)
                                                                               have q159 := Oom.fuse_cancel _ _ _ _ _ _ q148 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q161 := Oom.fuse_pos _ _ _ _ _ _ q160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q158
                                                                               have q162 := Oom.Laws.V_le _ _ (Oom.eq_le (hi c) _ (@Eq.refl ℕ (20 * c.dp)))
                                                                               have q163 := Oom.fuse_left _ _ _ _ _ _ q134 (Oom.V (20 * c.dp)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q164 := Oom.fuse_cancel _ _ _ _ _ _ q163 q60 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q166 := Oom.fuse_cancel _ _ _ _ _ _ q140 (Oom.V (20 * c.dp)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                               have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q168 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (20 * c.dp)) _ (@Eq.refl ℕ 20)
                                                                               have q169 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (20 * c.dp)) (Oom.dot (Int.ofNat 20)
                                                                                 (Oom.V c.dp) Oom.dotZ))) q168
                                                                               have q170 := Oom.fuse_pos _ _ _ _ _ _ q167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q169
                                                                               have q171 := Oom.fuse_neg _ _ _ _ _ _ q165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q170
                                                                               have q172 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q60 (Oom.dot (Int.ofNat 1) (Oom.V
                                                                                 (20 * c.dp)) Oom.dotZ)))) _ q162 q171
                                                                               have q173 := Oom.fuse_pos _ _ _ _ _ _ q144 rfl rfl rfl true _ q161 (Oom.FM.Forward.toHolds _ _ q172)
                                                                               have q174 := Oom.fuse_neg _ _ _ _ _ _ q139 rfl rfl rfl false false q173
                                                                               have q175 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q133 q174)
                                                                               have q176 := Oom.fuse_pos _ _ _ _ _ _ q115 rfl rfl rfl true _ q130 q175
                                                                               have q177 := Oom.fuse_neg _ _ _ _ _ _ q110 rfl rfl rfl false false q176
                                                                               have q178 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q93 (Oom.dot (Int.negSucc 0) q106 (Oom.dot
                                                                                 (Int.ofNat 1) q28 Oom.dotZ))))) _ (@Oom.Laws.V_sub_lo _ _ _ rfl) q177
                                                                               have q179 := Oom.fuse_pos _ _ _ _ _ _ q105 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q178)
                                                                               have q180 := Oom.fuse_neg _ _ _ _ _ _ q101 rfl rfl rfl false false q179
                                                                               have q181 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q96 q180)
                                                                               have q182 := Oom.fuse_pos _ _ _ _ _ _ q73 rfl rfl rfl true _ q91 q181
                                                                               have q183 := Oom.fuse_neg _ _ _ _ _ _ q68 rfl rfl rfl false false q182
                                                                               have q184 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q62 q183)
                                                                               have q185 := Oom.fuse_pos _ _ _ _ _ _ q38 rfl rfl rfl true _ q57 q184
                                                                               have q186 := Oom.fuse_neg _ _ _ _ _ _ q33 rfl rfl rfl false false q185
                                                                               have q187 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) q30 (Oom.dot
                                                                                 (Int.negSucc 0) q28 Oom.dotZ))))) _ (Oom.Laws.V_add_lo _ _ _ (@Eq.refl ℕ q2)) q186
                                                                               have q188 := Oom.fuse_cancel _ _ _ _ _ _ q148 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q189 := Oom.fuse_both _ _ _ _ _ _ q188 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                               have q190 := Oom.fuse_pos _ _ _ _ _ _ q189 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                                                 (Oom.FM.Forward.toHolds _ _ q187)
                                                                               have q192 := fun (q1 : Nat.lt q2 c.dH) => Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q7 (Oom.dot
                                                                                 (Int.ofNat 1) q5 Oom.dotZ)))) _ (Oom.Laws.V_lt _ _ q1) q26 q190
                                                                               have q194 := Oom.fuse_left _ _ _ _ _ _ q4 q28 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q195 := Oom.fuse_left _ _ _ _ _ _ q194 q30 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q196 := Oom.fuse_cancel _ _ _ _ _ _ q195 q7 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q197 := Oom.fuse_both _ _ _ _ _ _ q196 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q198 := Oom.fuse_right _ _ _ _ _ _ q10 (Oom.V c.dp) (Int.negSucc 1999) (Int.negSucc 1999) rfl
                                                                               have q199 := Oom.fuse_cancel _ _ _ _ _ _ q198 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                               have q200 := Oom.fuse_left _ _ _ _ _ _ q199 q28 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 q30 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q205 := fun (q203 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q30 (Oom.dot (Int.ofNat 1) q59 (Oom.dot
                                                                                 (Int.ofNat 1) q60 Oom.dotZ))))) => Oom.Laws.V_add_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q30 _ _ _
                                                                                 (@Oom.Order.step _ _ q60 q59 _ _ rfl) rfl) q203)
                                                                               have q206 := Oom.fuse_right _ _ _ _ _ _ q43 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                               have q207 := Oom.fuse_left _ _ _ _ _ _ q206 q60 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q208 := Oom.fuse_left _ _ _ _ _ _ q207 q59 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                               have q209 := Oom.fuse_cancel _ _ _ _ _ _ q208 q30 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q210 := Oom.fuse_both _ _ _ _ _ _ q209 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q211 := Oom.fuse_both _ _ _ _ _ _ q10 (Oom.V c.dp) (Int.ofNat 2000) (Int.negSucc 2019) (Int.negSucc 19) rfl
                                                                               have q212 := Oom.fuse_cancel _ _ _ _ _ _ q211 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                               have q213 := Oom.fuse_left _ _ _ _ _ _ q212 q60 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q214 := Oom.fuse_cancel _ _ _ _ _ _ q213 q59 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q216 := Oom.fuse_right _ _ _ _ _ _ q3 (Oom.V c.dp) (Int.negSucc 2019) (Int.ofNat 2020) rfl
                                                                               have q217 := Oom.fuse_right _ _ _ _ _ _ q216 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                               have q218 := Oom.fuse_left _ _ _ _ _ _ q217 q93 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q219 := Oom.fuse_cancel _ _ _ _ _ _ q218 q59 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q221 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V c.dp) (Int.ofNat 2020) (Int.negSucc 2019) rfl
                                                                               have q222 := Oom.fuse_cancel _ _ _ _ _ _ q221 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                               have q223 := Oom.fuse_cancel _ _ _ _ _ _ q222 q93 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                               have q224 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q225 := Oom.fuse_left _ _ _ _ _ _ q217 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q226 := Oom.fuse_left _ _ _ _ _ _ q225 q106 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                               have q227 := Oom.fuse_cancel _ _ _ _ _ _ q226 q93 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q229 := Oom.fuse_both _ _ _ _ _ _ q10 (Oom.V c.dp) (Int.ofNat 2020) (Int.negSucc 19) (Int.ofNat 2000) rfl
                                                                               have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                               have q231 := Oom.fuse_left _ _ _ _ _ _ q230 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q232 := Oom.fuse_cancel _ _ _ _ _ _ q231 q106 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q237 := fun (q234 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q106 (Oom.dot (Int.negSucc 0) q60 (Oom.dot
                                                                                 (Int.ofNat 1) q5 Oom.dotZ))))) (q235 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q106 Oom.dotZ))) => Oom.Laws.V_sub_up _ _ _ rfl
                                                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q106 _ _ _ (@Oom.Order.step _ _ q5 q60 _ _ rfl) rfl) q234) q235
                                                                               have q238 := Oom.fuse_right _ _ _ _ _ _ q77 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                               have q239 := Oom.fuse_left _ _ _ _ _ _ q238 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q240 := Oom.fuse_left _ _ _ _ _ _ q239 q60 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                               have q241 := Oom.fuse_cancel _ _ _ _ _ _ q240 q106 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q243 := Oom.fuse_left _ _ _ _ _ _ q81 (Oom.V c.dJ) (Int.negSucc 9) (Int.negSucc 9) rfl
                                                                               have q244 := Oom.fuse_left _ _ _ _ _ _ q243 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 q60 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q247 := Oom.fuse_pos _ _ _ _ _ _ q246 rfl rfl rfl true _ q25 q88
                                                                               have q248 := Oom.fuse_neg _ _ _ _ _ _ q242 rfl rfl rfl false false q247
                                                                               have q249 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10)
                                                                               have q250 := Oom.fuse_right _ _ _ _ _ _ q249 (Oom.V c.dp) (Int.negSucc 19) (Int.ofNat 2) rfl
                                                                               have q251 := Oom.fuse_right _ _ _ _ _ _ q250 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 0) rfl
                                                                               have q252 := Oom.fuse_cancel _ _ _ _ _ _ q251 q106 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q253 := Oom.fuse_both _ _ _ _ _ _ q252 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                               have q254 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999998)
                                                                               have q255 := Oom.fuse_both _ _ _ _ _ _ q254 (Oom.V c.dp) (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                               have q256 := Oom.fuse_cancel _ _ _ _ _ _ q255 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               let q259 := Oom.V (shield 1000000000000000000 * c.S)
                                                                               have q261 := fun (q258 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dp) (Oom.dot (Int.negSucc 0) q259 Oom.dotZ)))) =>
                                                                                 Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q259 _ _ _ rfl) q258)
                                                                               have q262 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                                               have q263 := Oom.fuse_left _ _ _ _ _ _ q262 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                               have q264 := Oom.fuse_cancel _ _ _ _ _ _ q263 q259 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q265 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                               have q266 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.ofNat 0)
                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q265
                                                                               let q268 := Oom.V (shield 1000000000000000000 * c.dS)
                                                                               have q270 := fun (q267 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q268 Oom.dotZ)))) =>
                                                                                 Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q268 _ _ _ rfl) q267)
                                                                               let q272 := Oom.V (shield 1000000000000000000 * c.R)
                                                                               have q274 := fun (q271 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q272 Oom.dotZ)))) =>
                                                                                 Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q272 _ _ _ rfl) q271)
                                                                               let q276 := Oom.V (shield 1000000000000000000 * c.R0)
                                                                               have q278 := fun (q275 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q276 Oom.dotZ)))) =>
                                                                                 Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q276 _ _ _ rfl) q275)
                                                                               have q279 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q280 := Oom.fuse_both _ _ _ _ _ _ q279 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999)
                                                                                 (Int.ofNat 0) rfl
                                                                               let q282 := Oom.V (shield 1000000000000000000 * c.M)
                                                                               have q284 := fun (q281 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q282 Oom.dotZ)))) =>
                                                                                 Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q282 _ _ _ rfl) q281)
                                                                               have q285 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q286 := Oom.fuse_both _ _ _ _ _ _ q285 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                               have q289 := fun (q287 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                                 (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q287)
                                                                               have q290 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                                               have q291 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ))
                                                                                 (And.right q290)
                                                                               have q292 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q293 := Oom.fuse_both _ _ _ _ _ _ q292 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                               have q294 := Oom.fuse_pos _ _ _ _ _ _ q293 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q291
                                                                               have q295 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q296 := Oom.fuse_cancel _ _ _ _ _ _ q295 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ
                                                                                 (Int.ofNat 1000000000000000000))
                                                                               have q298 := Oom.fuse_neg _ _ _ _ _ _ q297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q294
                                                                               have q299 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q289 q298)
                                                                               have q300 := Oom.fuse_pos _ _ _ _ _ _ q286 rfl rfl rfl true _ Oom.miss_zero q299
                                                                               have q301 := Oom.fuse_left _ _ _ _ _ _ q262 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                               have q302 := Oom.fuse_cancel _ _ _ _ _ _ q301 q282 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q303 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                                               have q304 := Oom.fuse_both _ _ _ _ _ _ q302 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q303
                                                                               have q305 := Oom.fuse_neg _ _ _ _ _ _ q304 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q300
                                                                               have q306 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q282 (Oom.dot (Int.negSucc 999999999999999999)
                                                                                 (Oom.V c.M) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q305
                                                                               have q307 := Oom.fuse_cancel _ _ _ _ _ _ q10 q282 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999)
                                                                                 (Int.ofNat 0) rfl
                                                                               have q309 := Oom.fuse_pos _ _ _ _ _ _ q308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q306)
                                                                               have q310 := Oom.fuse_left _ _ _ _ _ _ q3 q282 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q311 := Oom.fuse_cancel _ _ _ _ _ _ q310 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q312 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999)
                                                                                 (Int.ofNat 1000000000000000000000000000000000000) q303
                                                                               have q313 := Oom.fuse_neg _ _ _ _ _ _ q312 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q309
                                                                               have q314 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q284 q313)
                                                                               have q315 := Oom.fuse_pos _ _ _ _ _ _ q280 rfl rfl rfl true _ Oom.miss_zero q314
                                                                               have q316 := Oom.fuse_left _ _ _ _ _ _ q262 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                               have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 q276 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q318 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                               have q319 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                                 (Int.ofNat 1000000000000000000000000000000000000) q318
                                                                               have q320 := Oom.fuse_neg _ _ _ _ _ _ q319 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q315
                                                                               have q321 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q276 (Oom.dot (Int.negSucc 999999999999999999)
                                                                                 (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q320
                                                                               have q322 := Oom.fuse_cancel _ _ _ _ _ _ q10 q276 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q323 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                               have q324 := Oom.fuse_pos _ _ _ _ _ _ q323 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q321)
                                                                               have q325 := Oom.fuse_left _ _ _ _ _ _ q3 q276 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q326 := Oom.fuse_cancel _ _ _ _ _ _ q325 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q327 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q318
                                                                               have q328 := Oom.fuse_neg _ _ _ _ _ _ q327 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q324
                                                                               have q329 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q278 q328)
                                                                               have q330 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q331 := Oom.fuse_both _ _ _ _ _ _ q330 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                               have q332 := Oom.fuse_pos _ _ _ _ _ _ q331 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q329
                                                                               have q333 := Oom.fuse_left _ _ _ _ _ _ q262 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                               have q334 := Oom.fuse_cancel _ _ _ _ _ _ q333 q272 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q335 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                               have q336 := Oom.fuse_both _ _ _ _ _ _ q334 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q335
                                                                               have q337 := Oom.fuse_neg _ _ _ _ _ _ q336 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q332
                                                                               have q338 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q272 (Oom.dot (Int.negSucc 999999999999999999)
                                                                                 (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q337
                                                                               have q339 := Oom.fuse_cancel _ _ _ _ _ _ q10 q272 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q340 := Oom.fuse_both _ _ _ _ _ _ q339 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                               have q341 := Oom.fuse_pos _ _ _ _ _ _ q340 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q338)
                                                                               have q342 := Oom.fuse_left _ _ _ _ _ _ q3 q272 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q343 := Oom.fuse_cancel _ _ _ _ _ _ q342 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q344 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q335
                                                                               have q345 := Oom.fuse_neg _ _ _ _ _ _ q344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q341
                                                                               have q346 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q274 q345)
                                                                               have q347 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q348 := Oom.fuse_both _ _ _ _ _ _ q347 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                               have q349 := Oom.fuse_pos _ _ _ _ _ _ q348 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q346
                                                                               have q350 := Oom.fuse_left _ _ _ _ _ _ q262 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                               have q351 := Oom.fuse_cancel _ _ _ _ _ _ q350 q268 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q352 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                               have q353 := Oom.fuse_both _ _ _ _ _ _ q351 Oom.dotU (Int.ofNat 0)
                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q352
                                                                               have q354 := Oom.fuse_neg _ _ _ _ _ _ q353 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q349
                                                                               have q355 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q268 (Oom.dot (Int.negSucc 999999999999999999)
                                                                                 (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q354
                                                                               have q356 := Oom.fuse_cancel _ _ _ _ _ _ q10 q268 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q357 := Oom.fuse_both _ _ _ _ _ _ q356 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                               have q358 := Oom.fuse_pos _ _ _ _ _ _ q357 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q355)
                                                                               have q359 := Oom.fuse_left _ _ _ _ _ _ q3 q268 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q360 := Oom.fuse_cancel _ _ _ _ _ _ q359 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q361 := Oom.fuse_both _ _ _ _ _ _ q360 Oom.dotU (Int.ofNat 0)
                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q352
                                                                               have q362 := Oom.fuse_neg _ _ _ _ _ _ q361 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q358
                                                                               have q363 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q270 q362)
                                                                               have q364 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q365 := Oom.fuse_both _ _ _ _ _ _ q364 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                               have q366 := Oom.fuse_pos _ _ _ _ _ _ q365 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q363
                                                                               have q367 := Oom.fuse_neg _ _ _ _ _ _ q266 rfl rfl rfl false false q366
                                                                               have q368 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q259 (Oom.dot (Int.negSucc 999999999999999999)
                                                                                 (Oom.V c.S) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q367
                                                                               have q369 := Oom.fuse_cancel _ _ _ _ _ _ q10 q259 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q370 := Oom.fuse_both _ _ _ _ _ _ q369 Oom.dotU
                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                               have q371 := Oom.fuse_pos _ _ _ _ _ _ q370 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q368)
                                                                               have q372 := Oom.fuse_left _ _ _ _ _ _ q3 q259 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q373 := Oom.fuse_cancel _ _ _ _ _ _ q372 (Oom.V c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q374 := Oom.fuse_both _ _ _ _ _ _ q373 Oom.dotU (Int.ofNat 0)
                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q265
                                                                               have q375 := Oom.fuse_neg _ _ _ _ _ _ q374 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q371
                                                                               have q376 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q261 q375)
                                                                               have q377 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1)
                                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                               have q378 := Oom.fuse_cancel _ _ _ _ _ _ q377 (Oom.V c.dp) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q379 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                               have q380 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.ofNat 0)
                                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q379
                                                                               have q381 := Oom.fuse_pos _ _ _ _ _ _ q380 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q376
                                                                               have q384 := fun (q382 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                                 (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q382)
                                                                               have q385 := Oom.fuse_right _ _ _ _ _ _ q3 (Oom.V c.dp) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                               have q386 := Oom.fuse_left _ _ _ _ _ _ q385 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q387 := Oom.fuse_cancel _ _ _ _ _ _ q386 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q388 := Oom.fuse_both _ _ _ _ _ _ q387 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q389 := Oom.fuse_cancel _ _ _ _ _ _ q10 (Oom.V c.dp) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                                               have q390 := Oom.fuse_cancel _ _ _ _ _ _ q389 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q391 := Oom.fuse_both _ _ _ _ _ _ q390 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q392 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot
                                                                                 (Int.negSucc 999999999999999999) (Oom.V c.dp) Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                                               have q393 := Oom.fuse_pos _ _ _ _ _ _ q391 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q392
                                                                               have q394 := Oom.fuse_neg _ _ _ _ _ _ q388 rfl rfl rfl false false q393
                                                                               have q395 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q384 q394)
                                                                               have q396 := Oom.fuse_pos _ _ _ _ _ _ q257 rfl rfl rfl true _ q381 q395
                                                                               have q397 := Oom.fuse_neg _ _ _ _ _ _ q253 rfl rfl rfl false false q396
                                                                               have q398 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q237 q248 q397)
                                                                               have q399 := Oom.fuse_pos _ _ _ _ _ _ q233 rfl rfl rfl true _ q57 q398
                                                                               have q400 := Oom.fuse_neg _ _ _ _ _ _ q228 rfl rfl rfl false false q399
                                                                               have q401 := Oom.fuse_right _ _ _ _ _ _ q249 (Oom.V c.dp) (Int.negSucc 2019) (Int.ofNat 202) rfl
                                                                               have q402 := Oom.fuse_right _ _ _ _ _ _ q401 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 0) rfl
                                                                               have q403 := Oom.fuse_cancel _ _ _ _ _ _ q402 q93 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q404 := Oom.fuse_both _ _ _ _ _ _ q403 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q405 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999798)
                                                                               have q406 := Oom.fuse_both _ _ _ _ _ _ q405 (Oom.V c.dp) (Int.ofNat 202) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                               have q407 := Oom.fuse_cancel _ _ _ _ _ _ q406 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                               have q408 := Oom.fuse_both _ _ _ _ _ _ q407 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q409 := Oom.fuse_pos _ _ _ _ _ _ q408 rfl rfl rfl true _ q381 q395
                                                                               have q410 := Oom.fuse_neg _ _ _ _ _ _ q404 rfl rfl rfl false false q409
                                                                               have q411 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q93 (Oom.dot (Int.ofNat 1) q106 (Oom.dot
                                                                                 (Int.negSucc 0) q28 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q94)) _ (@Oom.Laws.V_sub_up _ _ _ rfl) q400 q410
                                                                               have q412 := Oom.fuse_pos _ _ _ _ _ _ q224 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q411)
                                                                               have q413 := Oom.fuse_neg _ _ _ _ _ _ q220 rfl rfl rfl false false q412
                                                                               have q414 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q59 (Oom.dot (Int.ofNat 1) q93 Oom.dotZ)))) _
                                                                                 (@Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl)) q413
                                                                               have q415 := Oom.fuse_pos _ _ _ _ _ _ q215 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q140 q60 _ _
                                                                                 (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero
                                                                                 (Oom.FM.Forward.toHolds _ _ q172)) (Oom.FM.Forward.toHolds _ _ q414)
                                                                               have q416 := Oom.fuse_neg _ _ _ _ _ _ q210 rfl rfl rfl false false q415
                                                                               have q417 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q205 q416)
                                                                               have q418 := Oom.fuse_pos _ _ _ _ _ _ q202 rfl rfl rfl true _ q130 q417
                                                                               have q419 := Oom.fuse_neg _ _ _ _ _ _ q197 rfl rfl rfl false false q418
                                                                               have q423 := Oom.fuse_left _ _ _ _ _ _ q27 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q424 := Oom.fuse_cancel _ _ _ _ _ _ q423 q7 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                               have q425 := Oom.fuse_both _ _ _ _ _ _ q424 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                               have q426 := Oom.fuse_neg _ _ _ _ _ _ q425 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q161
                                                                               have q428 := Oom.fuse_both _ _ _ _ _ _ q188 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                               have q431 := fun (q193 : Nat.lt c.dH q2) => have q422 := (fun (q420 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot
                                                                                 (Int.negSucc 0) q5 Oom.dotZ)))) => Oom.Laws.V_lt _ _ q193 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q5 q7 _ _ rfl) q420) :);
                                                                                 have q427 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q422 q426) :); have q429 := (Oom.fuse_pos _ _ _ _ _ _ q428 (@Eq.refl Bool true)
                                                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q427 :);
                                                                                 (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q7 (Oom.dot (Int.ofNat 1) q30 (Oom.dot
                                                                                    (Int.ofNat 1) q28 Oom.dotZ))))) _ (Oom.Laws.V_add_up _ _ _ (@Eq.refl ℕ q2)) q419 q429 :)
                                                                               exact Nat.le_antisymm (Nat.le_of_not_gt q192) (Nat.le_of_not_gt q431)))
  { toEquiv := (Equiv.arrowCongr e (Equiv.refl _)).trans
      ((Equiv.sumArrowEquivProdArrow ..).trans
        ((Equiv.sumArrowEquivProdArrow ..).prodCongr (Equiv.refl _)))
    map_add' := fun _ _ => rfl }

/-- High bits encode slice. -/
def slice : Vec (hi c) ≃ c.Slice := Fintype.equivOfCardEq (by (set_option backward.isDefEq.respectTransparency false in
                                                               let q2 := c.H / c.q
                                                               let q3 := Fintype.card (Fin q2)
                                                               have q4 := @Nat.instNeZeroSucc 1
                                                               have q5 := Oom.eq_le _ _ (@Oom.fcard (Vec (hi c)) Pi.instFintype)
                                                               have q6 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                               let q7 := Oom.V c.dp
                                                               have q8 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.ofNat 20) (Int.negSucc 19) rfl
                                                               let q9 := Oom.L (Nat.card (Vec (hi c)))
                                                               have q10 := Oom.fuse_left _ _ _ _ _ _ q8 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               let q11 := Oom.L (Fintype.card (Vec (hi c)))
                                                               have q12 := Oom.fuse_cancel _ _ _ _ _ _ q10 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q14 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                               have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q7 (Int.negSucc 19) (Int.ofNat 20) rfl
                                                               have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                               have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q18 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector (hi c)))
                                                               have q19 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ hi c :))
                                                               have q20 := Oom.Laws.V_le _ _ (Oom.eq_le (hi c) _ (@Eq.refl ℕ (20 * c.dp)))
                                                               have q21 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.V (20 * c.dp)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V (hi c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q23 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q24 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V (20 * c.dp)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                               have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q26 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (20 * c.dp)) _ (@Eq.refl ℕ 20)
                                                               have q27 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (20 * c.dp)) (Oom.dot (Int.ofNat 20) q7 Oom.dotZ))) q26
                                                               have q28 := Oom.fuse_pos _ _ _ _ _ _ q25 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q27
                                                               have q29 := Oom.fuse_neg _ _ _ _ _ _ q23 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q28
                                                               have q30 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (hi c)) (Oom.dot (Int.ofNat 1) (Oom.V
                                                                 (20 * c.dp)) Oom.dotZ)))) _ q20 q29
                                                               have q31 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V (hi c)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                               have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q33 := Oom.fuse_pos _ _ _ _ _ _ q32 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q30)
                                                               have q34 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.V (hi c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               let q35 := Oom.L (2 ^ hi c)
                                                               have q36 := Oom.fuse_cancel _ _ _ _ _ _ q34 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q38 := Oom.fuse_neg _ _ _ _ _ _ q37 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q33
                                                               have q39 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q35 (Oom.dot (Int.ofNat 1) (Oom.V (hi c)) Oom.dotZ)))) _ q19 q38
                                                               have q40 := Oom.fuse_cancel _ _ _ _ _ _ q15 q35 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                               have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q42 := Oom.fuse_pos _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q39)
                                                               have q43 := Oom.fuse_left _ _ _ _ _ _ q8 q35 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q44 := Oom.fuse_cancel _ _ _ _ _ _ q43 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q46 := Oom.fuse_neg _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q42
                                                               have q47 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q9 (Oom.dot (Int.ofNat 1) q35 Oom.dotZ)))) _ q18 q46
                                                               have q48 := Oom.fuse_pos _ _ _ _ _ _ q17 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q47)
                                                               have q49 := Oom.fuse_neg _ _ _ _ _ _ q13 rfl rfl rfl false false q48
                                                               let q51 := Oom.L q3
                                                               have q54 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.negSucc 19) (Int.ofNat 20) rfl
                                                               have q55 := Oom.fuse_left _ _ _ _ _ _ q54 q51 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               let q59 := Oom.L (Nat.card (Fin q2))
                                                               have q60 := Oom.eq_bwd _ _ (@Oom.fcard (Fin q2) (Fin.fintype q2))
                                                               have q62 := fun (q58 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q51 (Oom.dot (Int.negSucc 0) q59 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                                 (Oom.eq_le _ _ q60) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q59 q51 _ _ rfl) q58)
                                                               let q64 := Oom.L q2
                                                               let q65 := Oom.dot (Int.negSucc 0) q64 Oom.dotZ
                                                               have q67 := fun (q63 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q59 q65))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                                                 (Nat.card_fin q2))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q64 q59 _ q65 rfl) q63)
                                                               let q69 := Oom.L c.q
                                                               let q70 := Oom.L c.H
                                                               have q72 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                                               have q73 := Oom.binary_eq _ _ (Scale.H_eq c) (Binary.pow c.dH q72)
                                                               have q74 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q72)
                                                               have q75 := Oom.binary_eq _ _ (Scale.q_eq c) (Binary.div q73 (Binary.pow 20 q74))
                                                               have q77 := fun (q68 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q64 (Oom.dot (Int.ofNat 1) q69 (Oom.dot (Int.negSucc 0) q70 Oom.dotZ)))))
                                                                 (q71 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q69 Oom.dotZ))) => Oom.Laws.L_div_exact _ _ _ rfl q73 q75 (@Oom.Order.restore _ _ _ _
                                                                 (@Oom.Order.ins _ q64 _ _ _ (@Oom.Order.step _ _ q70 q69 _ _ rfl) rfl) q68) q71
                                                               have q78 := Oom.fuse_left _ _ _ _ _ _ q54 q70 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q79 := Oom.fuse_left _ _ _ _ _ _ q78 q69 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q80 := Oom.fuse_cancel _ _ _ _ _ _ q79 q64 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q82 := Oom.fuse_cancel _ _ _ _ _ _ q14 q7 (Int.ofNat 20) (Int.negSucc 19) rfl
                                                               have q83 := Oom.fuse_right _ _ _ _ _ _ q82 (Oom.V c.dJ) (Int.ofNat 10) (Int.ofNat 10) rfl
                                                               have q84 := Oom.fuse_left _ _ _ _ _ _ q83 q70 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q69 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               let q88 := Oom.L (2 ^ c.dH)
                                                               have q90 := fun (q87 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q70 (Oom.dot (Int.negSucc 0) q88 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                                 (Oom.eq_bwd _ _ (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q88 q70 _ _ rfl) q87)
                                                               have q91 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                               have q92 := Oom.fuse_left _ _ _ _ _ _ q91 q88 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q93 := Oom.fuse_cancel _ _ _ _ _ _ q92 q70 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q95 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH :))
                                                               have q98 := fun (q96 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dH) (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) Oom.dotZ)))) =>
                                                                 Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q96)
                                                               have q99 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                               have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q102 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                               have q103 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (10 * c.dJ)) (Oom.dot (Int.negSucc 9) (Oom.V c.dJ) Oom.dotZ))) q102
                                                               have q104 := Oom.fuse_pos _ _ _ _ _ _ q101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q103
                                                               have q105 := Oom.fuse_left _ _ _ _ _ _ q91 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q106 := Oom.fuse_cancel _ _ _ _ _ _ q105 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q107 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q108 := Oom.fuse_neg _ _ _ _ _ _ q107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q104
                                                               have q109 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q98 q108)
                                                               have q110 := Oom.fuse_cancel _ _ _ _ _ _ q99 (Oom.V c.dH) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q112 := Oom.fuse_pos _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q109
                                                               have q113 := Oom.fuse_left _ _ _ _ _ _ q91 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q88 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q116 := Oom.fuse_neg _ _ _ _ _ _ q115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q112
                                                               have q117 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q88 (Oom.dot (Int.negSucc 0) (Oom.V c.dH) Oom.dotZ)))) _ q95 q116
                                                               have q118 := Oom.fuse_cancel _ _ _ _ _ _ q99 q88 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q120 := Oom.fuse_pos _ _ _ _ _ _ q119 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q117)
                                                               have q121 := Oom.fuse_neg _ _ _ _ _ _ q94 rfl rfl rfl false false q120
                                                               have q122 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q90 q121)
                                                               have q123 := Oom.fuse_cancel _ _ _ _ _ _ q99 q70 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q125 := Oom.fuse_pos _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q122
                                                               have q126 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.q_eq c))
                                                               have q127 := Oom.fuse_right _ _ _ _ _ _ q54 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                               let q128 := Oom.L (c.H / c.p ^ 20)
                                                               have q129 := Oom.fuse_left _ _ _ _ _ _ q127 q128 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q130 := Oom.fuse_cancel _ _ _ _ _ _ q129 q69 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               let q133 := Oom.L (c.p ^ 20)
                                                               let q135 := Oom.dot (Int.negSucc 0) q128 Oom.dotZ
                                                               have q136 := Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.H / c.p ^ 20 :))
                                                               have q138 := fun (q132 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q128 (Oom.dot (Int.negSucc 0) q133 (Oom.dot (Int.ofNat 1) q70 Oom.dotZ)))))
                                                                 (q134 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q135)) => And.left q136 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q128 _ _ _
                                                                 (@Oom.Order.step _ _ q70 q133 _ _ rfl) rfl) q132) q134
                                                               have q139 := Oom.fuse_left _ _ _ _ _ _ q127 q70 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q140 := Oom.fuse_left _ _ _ _ _ _ q139 q133 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                               have q141 := Oom.fuse_cancel _ _ _ _ _ _ q140 q128 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q142 := Oom.fuse_both _ _ _ _ _ _ q141 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q143 := Oom.fuse_left _ _ _ _ _ _ q82 (Oom.V c.dJ) (Int.negSucc 9) (Int.negSucc 9) rfl
                                                               have q144 := Oom.fuse_left _ _ _ _ _ _ q143 q70 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q145 := Oom.fuse_cancel _ _ _ _ _ _ q144 q133 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q147 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.H_eq c))
                                                               have q148 := Oom.fuse_right _ _ _ _ _ _ q6 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                               have q149 := Oom.fuse_left _ _ _ _ _ _ q148 q88 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q150 := Oom.fuse_cancel _ _ _ _ _ _ q149 q70 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q152 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dH :))
                                                               have q153 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
                                                               have q154 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                               have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                               have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q157 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                               have q158 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) (Oom.dot (Int.ofNat 10) (Oom.V c.dJ) Oom.dotZ))) q157
                                                               have q159 := Oom.fuse_pos _ _ _ _ _ _ q156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q158
                                                               have q160 := Oom.fuse_left _ _ _ _ _ _ q148 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q161 := Oom.fuse_cancel _ _ _ _ _ _ q160 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q162 := Oom.fuse_both _ _ _ _ _ _ q161 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q163 := Oom.fuse_neg _ _ _ _ _ _ q162 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q159
                                                               have q164 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V c.dH) (Oom.dot (Int.ofNat 1) (Oom.V
                                                                 (10 * c.dJ)) Oom.dotZ)))) _ q153 q163
                                                               have q165 := Oom.fuse_cancel _ _ _ _ _ _ q154 (Oom.V c.dH) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                               have q166 := Oom.fuse_both _ _ _ _ _ _ q165 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q167 := Oom.fuse_pos _ _ _ _ _ _ q166 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q164)
                                                               have q168 := Oom.fuse_left _ _ _ _ _ _ q148 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q169 := Oom.fuse_cancel _ _ _ _ _ _ q168 q88 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q171 := Oom.fuse_neg _ _ _ _ _ _ q170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q167
                                                               have q172 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q88 (Oom.dot (Int.ofNat 1) (Oom.V c.dH) Oom.dotZ)))) _ q152 q171
                                                               have q173 := Oom.fuse_cancel _ _ _ _ _ _ q154 q88 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                               have q174 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q175 := Oom.fuse_pos _ _ _ _ _ _ q174 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q172)
                                                               have q176 := Oom.fuse_neg _ _ _ _ _ _ q151 rfl rfl rfl false false q175
                                                               have q177 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q70 (Oom.dot (Int.ofNat 1) q88 Oom.dotZ)))) _ q147 q176
                                                               have q178 := Oom.fuse_cancel _ _ _ _ _ _ q154 q70 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                               have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q180 := Oom.fuse_pos _ _ _ _ _ _ q179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q177)
                                                               have q181 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ 20 :)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                                               have q182 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20)
                                                               have q183 := Oom.fuse_right _ _ _ _ _ _ q182 q7 (Int.negSucc 19) (Int.ofNat 1) rfl
                                                               have q184 := Oom.fuse_left _ _ _ _ _ _ q183 (Oom.L c.p) (Int.negSucc 19) (Int.negSucc 0) rfl
                                                               have q185 := Oom.fuse_cancel _ _ _ _ _ _ q184 q133 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q189 := fun (q187 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) =>
                                                                 Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q187)
                                                               have q190 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q191 := Oom.fuse_left _ _ _ _ _ _ q190 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q192 := Oom.fuse_cancel _ _ _ _ _ _ q191 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q194 := Oom.fuse_cancel _ _ _ _ _ _ q14 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                               have q195 := Oom.fuse_cancel _ _ _ _ _ _ q194 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q197 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                                               have q198 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q7 Oom.dotZ)) :) q197
                                                               have q199 := Oom.fuse_pos _ _ _ _ _ _ q196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q198
                                                               have q200 := Oom.fuse_neg _ _ _ _ _ _ q193 rfl rfl rfl false false q199
                                                               have q201 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q189 q200)
                                                               have q202 := Oom.fuse_cancel _ _ _ _ _ _ q194 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q204 := Oom.fuse_pos _ _ _ _ _ _ q203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q201
                                                               have q205 := Oom.fuse_neg _ _ _ _ _ _ q186 rfl rfl rfl false false q204
                                                               have q206 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q133 (Oom.dot (Int.negSucc 19) (Oom.L c.p) Oom.dotZ)))) _ q181 q205
                                                               have q207 := Oom.fuse_pos _ _ _ _ _ _ q146 rfl rfl rfl true _ q180 (Oom.FM.Forward.toHolds _ _ q206)
                                                               have q208 := Oom.fuse_neg _ _ _ _ _ _ q142 rfl rfl rfl false false q207
                                                               have q209 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
                                                               have q210 := Oom.fuse_both _ _ _ _ _ _ q209 q7 (Int.ofNat 20) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999979) rfl
                                                               have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 1) rfl
                                                               have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                               let q214 := Oom.V (shield 1000000000000000000 * c.S)
                                                               have q216 := fun (q213 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) q214 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                 (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q214 q7 _ _ rfl) q213)
                                                               have q217 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                               have q218 := Oom.fuse_left _ _ _ _ _ _ q217 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                               have q219 := Oom.fuse_cancel _ _ _ _ _ _ q218 q214 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q220 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               have q221 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.ofNat 0)
                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q220
                                                               let q223 := Oom.V (shield 1000000000000000000 * c.dS)
                                                               have q225 := fun (q222 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q223 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                 (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q223 _ _ _ rfl) q222)
                                                               let q227 := Oom.V (shield 1000000000000000000 * c.R)
                                                               have q229 := fun (q226 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q227 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                 (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q227 _ _ _ rfl) q226)
                                                               let q231 := Oom.V (shield 1000000000000000000 * c.R0)
                                                               have q233 := fun (q230 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q231 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                 (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q231 _ _ _ rfl) q230)
                                                               have q234 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                               let q237 := Oom.V (shield 1000000000000000000 * c.M)
                                                               have q239 := fun (q236 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q237 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                 (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q237 _ _ _ rfl) q236)
                                                               have q240 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q241 := Oom.fuse_both _ _ _ _ _ _ q240 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                               have q244 := fun (q242 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                 (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q242)
                                                               have q245 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                               have q246 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q245)
                                                               have q247 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                               have q249 := Oom.fuse_pos _ _ _ _ _ _ q248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q246
                                                               have q250 := Oom.fuse_left _ _ _ _ _ _ q6 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q251 := Oom.fuse_cancel _ _ _ _ _ _ q250 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                               have q253 := Oom.fuse_neg _ _ _ _ _ _ q252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q249
                                                               have q254 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q244 q253)
                                                               have q255 := Oom.fuse_pos _ _ _ _ _ _ q241 rfl rfl rfl true _ Oom.miss_zero q254
                                                               have q256 := Oom.fuse_left _ _ _ _ _ _ q217 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                               have q257 := Oom.fuse_cancel _ _ _ _ _ _ q256 q237 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q258 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                               have q259 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q258
                                                               have q260 := Oom.fuse_neg _ _ _ _ _ _ q259 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q255
                                                               have q261 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q237 (Oom.dot (Int.negSucc 999999999999999999)
                                                                 (Oom.V c.M) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q260
                                                               have q262 := Oom.fuse_cancel _ _ _ _ _ _ q14 q237 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                               have q264 := Oom.fuse_pos _ _ _ _ _ _ q263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q261)
                                                               have q265 := Oom.fuse_left _ _ _ _ _ _ q6 q237 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q266 := Oom.fuse_cancel _ _ _ _ _ _ q265 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q267 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q258
                                                               have q268 := Oom.fuse_neg _ _ _ _ _ _ q267 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q264
                                                               have q269 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q239 q268)
                                                               have q270 := Oom.fuse_pos _ _ _ _ _ _ q235 rfl rfl rfl true _ Oom.miss_zero q269
                                                               have q271 := Oom.fuse_left _ _ _ _ _ _ q217 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                               have q272 := Oom.fuse_cancel _ _ _ _ _ _ q271 q231 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q273 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                               have q274 := Oom.fuse_both _ _ _ _ _ _ q272 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                 (Int.ofNat 1000000000000000000000000000000000000) q273
                                                               have q275 := Oom.fuse_neg _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q270
                                                               have q276 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q231 (Oom.dot (Int.negSucc 999999999999999999)
                                                                 (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q275
                                                               have q277 := Oom.fuse_cancel _ _ _ _ _ _ q14 q231 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q278 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                               have q279 := Oom.fuse_pos _ _ _ _ _ _ q278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q276)
                                                               have q280 := Oom.fuse_left _ _ _ _ _ _ q6 q231 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q281 := Oom.fuse_cancel _ _ _ _ _ _ q280 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q273
                                                               have q283 := Oom.fuse_neg _ _ _ _ _ _ q282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q279
                                                               have q284 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q233 q283)
                                                               have q285 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q286 := Oom.fuse_both _ _ _ _ _ _ q285 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                               have q287 := Oom.fuse_pos _ _ _ _ _ _ q286 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q284
                                                               have q288 := Oom.fuse_left _ _ _ _ _ _ q217 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                               have q289 := Oom.fuse_cancel _ _ _ _ _ _ q288 q227 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q290 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               have q291 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q290
                                                               have q292 := Oom.fuse_neg _ _ _ _ _ _ q291 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q287
                                                               have q293 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q227 (Oom.dot (Int.negSucc 999999999999999999)
                                                                 (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q292
                                                               have q294 := Oom.fuse_cancel _ _ _ _ _ _ q14 q227 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q295 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                               have q296 := Oom.fuse_pos _ _ _ _ _ _ q295 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q293)
                                                               have q297 := Oom.fuse_left _ _ _ _ _ _ q6 q227 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q298 := Oom.fuse_cancel _ _ _ _ _ _ q297 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q290
                                                               have q300 := Oom.fuse_neg _ _ _ _ _ _ q299 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q296
                                                               have q301 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q229 q300)
                                                               have q302 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q303 := Oom.fuse_both _ _ _ _ _ _ q302 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                               have q304 := Oom.fuse_pos _ _ _ _ _ _ q303 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q301
                                                               have q305 := Oom.fuse_left _ _ _ _ _ _ q217 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                               have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 q223 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q307 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               have q308 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q307
                                                               have q309 := Oom.fuse_neg _ _ _ _ _ _ q308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q304
                                                               have q310 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q223 (Oom.dot (Int.negSucc 999999999999999999)
                                                                 (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q309
                                                               have q311 := Oom.fuse_cancel _ _ _ _ _ _ q14 q223 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q312 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                               have q313 := Oom.fuse_pos _ _ _ _ _ _ q312 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q310)
                                                               have q314 := Oom.fuse_left _ _ _ _ _ _ q6 q223 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q315 := Oom.fuse_cancel _ _ _ _ _ _ q314 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q316 := Oom.fuse_both _ _ _ _ _ _ q315 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q307
                                                               have q317 := Oom.fuse_neg _ _ _ _ _ _ q316 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q313
                                                               have q318 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q225 q317)
                                                               have q319 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                               have q321 := Oom.fuse_pos _ _ _ _ _ _ q320 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q318
                                                               have q322 := Oom.fuse_neg _ _ _ _ _ _ q221 rfl rfl rfl false false q321
                                                               have q323 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q214 (Oom.dot (Int.negSucc 999999999999999999)
                                                                 (Oom.V c.S) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q322
                                                               have q324 := Oom.fuse_cancel _ _ _ _ _ _ q14 q214 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q325 := Oom.fuse_both _ _ _ _ _ _ q324 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                               have q326 := Oom.fuse_pos _ _ _ _ _ _ q325 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q323)
                                                               have q327 := Oom.fuse_left _ _ _ _ _ _ q6 q214 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q328 := Oom.fuse_cancel _ _ _ _ _ _ q327 q7 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q329 := Oom.fuse_both _ _ _ _ _ _ q328 Oom.dotU (Int.ofNat 0)
                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q220
                                                               have q330 := Oom.fuse_neg _ _ _ _ _ _ q329 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q326
                                                               have q331 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q216 q330)
                                                               have q332 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980)
                                                                 (Int.ofNat 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                               have q333 := Oom.fuse_cancel _ _ _ _ _ _ q332 q7 (Int.negSucc 9999999999999999979) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q334 := @Eq.refl ℤ (Int.negSucc 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               have q335 := Oom.fuse_both _ _ _ _ _ _ q333 Oom.dotU (Int.negSucc 0)
                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q334
                                                               have q336 := Oom.fuse_pos _ _ _ _ _ _ q335 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q331
                                                               have q339 := fun (q337 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                 (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q337)
                                                               have q340 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                               have q341 := Oom.fuse_left _ _ _ _ _ _ q340 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q342 := Oom.fuse_cancel _ _ _ _ _ _ q341 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q343 := Oom.fuse_both _ _ _ _ _ _ q342 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q344 := Oom.fuse_cancel _ _ _ _ _ _ q14 q7 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                               have q345 := Oom.fuse_cancel _ _ _ _ _ _ q344 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q346 := Oom.fuse_both _ _ _ _ _ _ q345 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q347 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot
                                                                 (Int.negSucc 999999999999999999) q7 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                               have q348 := Oom.fuse_pos _ _ _ _ _ _ q346 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q347
                                                               have q349 := Oom.fuse_neg _ _ _ _ _ _ q343 rfl rfl rfl false false q348
                                                               have q350 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q339 q349)
                                                               have q351 := Oom.fuse_pos _ _ _ _ _ _ q212 rfl rfl rfl true _ q336 q350
                                                               have q352 := Oom.fuse_cancel _ _ _ _ _ _ q127 q128 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q353 := Oom.fuse_both _ _ _ _ _ _ q352 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                               have q354 := Oom.fuse_neg _ _ _ _ _ _ q353 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q351
                                                               have q355 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q138 q208 q354)
                                                               have q356 := Oom.fuse_cancel _ _ _ _ _ _ q82 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                               have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 q128 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                               have q358 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q359 := Oom.fuse_pos _ _ _ _ _ _ q358 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q355
                                                               have q360 := Oom.fuse_neg _ _ _ _ _ _ q131 rfl rfl rfl false false q359
                                                               have q361 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q69 (Oom.dot (Int.ofNat 1) q128 Oom.dotZ)))) _ q126 q360
                                                               have q362 := Oom.fuse_pos _ _ _ _ _ _ q86 rfl rfl rfl true _ q125 (Oom.FM.Forward.toHolds _ _ q361)
                                                               have q363 := Oom.fuse_neg _ _ _ _ _ _ q81 rfl rfl rfl false false q362
                                                               have q364 := Oom.fuse_right _ _ _ _ _ _ q14 q7 (Int.ofNat 20) (Int.ofNat 20) rfl
                                                               have q365 := Oom.fuse_right _ _ _ _ _ _ q364 (Oom.V c.dJ) (Int.negSucc 9) (Int.negSucc 9) rfl
                                                               have q366 := Oom.fuse_cancel _ _ _ _ _ _ q365 q69 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                               have q370 := fun (q368 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q69 q135))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                                                 (Scale.q_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q128 q69 _ q135 rfl) q368)
                                                               have q371 := Oom.fuse_right _ _ _ _ _ _ q8 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                               have q372 := Oom.fuse_left _ _ _ _ _ _ q371 q128 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q373 := Oom.fuse_cancel _ _ _ _ _ _ q372 q69 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q374 := Oom.fuse_both _ _ _ _ _ _ q373 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               let q377 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q133 Oom.dotZ)
                                                               have q379 := fun (q375 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q128 (Oom.dot (Int.ofNat 1) q133 (Oom.dot (Int.negSucc 0) q70 Oom.dotZ)))))
                                                                 (q376 : Oom.Miss false q377) => Oom.Laws.L_div_exact _ _ _ rfl q73 (Binary.pow 20 q74) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q128 _ _ _
                                                                 (@Oom.Order.step _ _ q70 q133 _ _ rfl) rfl) q375) q376
                                                               have q380 := Oom.fuse_left _ _ _ _ _ _ q371 q70 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q381 := Oom.fuse_left _ _ _ _ _ _ q380 q133 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                               have q382 := Oom.fuse_cancel _ _ _ _ _ _ q381 q128 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q383 := Oom.fuse_both _ _ _ _ _ _ q382 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q384 := Oom.fuse_left _ _ _ _ _ _ q15 (Oom.V c.dJ) (Int.ofNat 10) (Int.ofNat 10) rfl
                                                               have q385 := Oom.fuse_left _ _ _ _ _ _ q384 q70 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q386 := Oom.fuse_cancel _ _ _ _ _ _ q385 q133 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q388 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ 20 :)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                                               have q389 := Oom.fuse_right _ _ _ _ _ _ q182 q7 (Int.ofNat 20) (Int.negSucc 0) rfl
                                                               have q390 := Oom.fuse_left _ _ _ _ _ _ q389 (Oom.L c.p) (Int.ofNat 20) (Int.ofNat 1) rfl
                                                               have q391 := Oom.fuse_cancel _ _ _ _ _ _ q390 q133 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q392 := Oom.fuse_both _ _ _ _ _ _ q391 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q393 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                                               have q394 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                               have q395 := Oom.fuse_left _ _ _ _ _ _ q394 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q396 := Oom.fuse_cancel _ _ _ _ _ _ q395 (Oom.L c.p) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q397 := Oom.fuse_both _ _ _ _ _ _ q396 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q398 := Oom.fuse_cancel _ _ _ _ _ _ q14 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q399 := Oom.fuse_cancel _ _ _ _ _ _ q398 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                               have q400 := Oom.fuse_both _ _ _ _ _ _ q399 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q401 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                                               have q402 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q7 Oom.dotZ)) :) q401
                                                               have q403 := Oom.fuse_pos _ _ _ _ _ _ q400 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q402
                                                               have q404 := Oom.fuse_neg _ _ _ _ _ _ q397 rfl rfl rfl false false q403
                                                               have q405 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.p) (Oom.dot (Int.ofNat 1) (Oom.L
                                                                 (2 ^ c.dp)) Oom.dotZ))) :) _ q393 q404
                                                               have q406 := Oom.fuse_cancel _ _ _ _ _ _ q398 (Oom.L c.p) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                               have q407 := Oom.fuse_both _ _ _ _ _ _ q406 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q408 := Oom.fuse_pos _ _ _ _ _ _ q407 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q405)
                                                               have q409 := Oom.fuse_neg _ _ _ _ _ _ q392 rfl rfl rfl false false q408
                                                               have q410 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                               have q411 := Oom.fuse_cancel _ _ _ _ _ _ q410 q7 (Int.negSucc 19) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q412 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                               have q413 := Oom.fuse_both _ _ _ _ _ _ q411 Oom.dotU (Int.negSucc 0)
                                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q412
                                                               have q414 := Oom.fuse_pos _ _ _ _ _ _ q413 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q331
                                                               have q415 := Oom.fuse_cancel _ _ _ _ _ _ q8 q133 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                               have q417 := Oom.fuse_neg _ _ _ _ _ _ q416 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q414
                                                               have q418 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q133 (Oom.dot (Int.ofNat 20) (Oom.L c.p) Oom.dotZ))))
                                                                 (Oom.Miss false q377) _ q388 q409 q417
                                                               have q419 := Oom.fuse_pos _ _ _ _ _ _ q387 rfl rfl rfl true _ q125 (Oom.FM.Forward.toHolds _ _ q418)
                                                               have q420 := Oom.fuse_neg _ _ _ _ _ _ q383 rfl rfl rfl false false q419
                                                               have q421 := Oom.fuse_right _ _ _ _ _ _ q14 q7 (Int.negSucc 19) (Int.negSucc 19) rfl
                                                               have q422 := Oom.fuse_cancel _ _ _ _ _ _ q421 q133 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q423 := Oom.fuse_both _ _ _ _ _ _ q422 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                               have q424 := Oom.fuse_pos _ _ _ _ _ _ q413 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q331
                                                               have q425 := Oom.fuse_pos _ _ _ _ _ _ q423 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q424 (Oom.FM.Forward.toHolds _ _ q206)
                                                               have q426 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q128 (Oom.dot (Int.negSucc 9) (Oom.V c.dJ) (Oom.dot
                                                                 (Int.ofNat 20) q7 Oom.dotZ))))) _ q425
                                                               have q427 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q379 q420 q426)
                                                               have q428 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                               have q429 := Oom.fuse_cancel _ _ _ _ _ _ q428 q128 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q430 := Oom.fuse_both _ _ _ _ _ _ q429 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q431 := Oom.fuse_pos _ _ _ _ _ _ q430 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q427
                                                               have q432 := Oom.fuse_neg _ _ _ _ _ _ q374 rfl rfl rfl false false q431
                                                               have q433 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q370 q432)
                                                               have q434 := Oom.fuse_pos _ _ _ _ _ _ q367 rfl rfl rfl false _ (@Oom.fuse_pos _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _
                                                                 (@Oom.fuse_pos _ _ _ _ _ _ q335 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.miss_neg _ _ (@Eq.refl Bool true)) q331) q350) q433
                                                               have q435 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q64 (Oom.dot (Int.negSucc 19) q7 Oom.dotZ)))) _ q434
                                                               have q436 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q77 q363 q435)
                                                               have q437 := Oom.fuse_cancel _ _ _ _ _ _ q82 q64 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q438 := Oom.fuse_both _ _ _ _ _ _ q437 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q439 := Oom.fuse_pos _ _ _ _ _ _ q438 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q436
                                                               have q440 := Oom.fuse_left _ _ _ _ _ _ q54 q64 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q441 := Oom.fuse_cancel _ _ _ _ _ _ q440 q59 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q442 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q443 := Oom.fuse_neg _ _ _ _ _ _ q442 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q439
                                                               have q444 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q67 q443)
                                                               have q445 := Oom.fuse_cancel _ _ _ _ _ _ q82 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q446 := Oom.fuse_both _ _ _ _ _ _ q445 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q447 := Oom.fuse_pos _ _ _ _ _ _ q446 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q444
                                                               have q448 := Oom.fuse_left _ _ _ _ _ _ q54 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q449 := Oom.fuse_cancel _ _ _ _ _ _ q448 q51 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q450 := Oom.fuse_both _ _ _ _ _ _ q449 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q451 := Oom.fuse_neg _ _ _ _ _ _ q450 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q447
                                                               have q452 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q62 q451)
                                                               have q453 := Oom.fuse_cancel _ _ _ _ _ _ q82 q51 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q454 := Oom.fuse_both _ _ _ _ _ _ q453 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q455 := Oom.fuse_pos _ _ _ _ _ _ q454 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q452
                                                               have q456 := Oom.fuse_neg _ _ _ _ _ _ q57 rfl rfl rfl true true q455
                                                               have q458 := Oom.fuse_cancel _ _ _ _ _ _ q82 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q459 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q462 := fun (q1 : Nat.lt q3 (Fintype.card (Vec (hi c)))) => have q53 := (fun (q50 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot
                                                                 (Int.negSucc 0) q51 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q51 q11 _ _ rfl) q50) :);
                                                                 have q457 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q53 q456) :); have q460 := (Oom.fuse_pos _ _ _ _ _ _ q459 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                 (@Eq.refl Bool true) false _ Oom.miss_zero q457 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q11 (Oom.dot
                                                                                                                        (Int.ofNat 1) q9 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q5) q49 q460 :)
                                                               have q464 := Oom.eq_le _ _ (@Oom.fcard (Fin q2) (Fin.fintype q2))
                                                               have q465 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q2))
                                                               have q469 := fun (q466 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q64 (Oom.dot (Int.negSucc 0) q69 (Oom.dot (Int.ofNat 1) q70 Oom.dotZ)))))
                                                                 (q467 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q65)) => And.left (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ q2)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q64 _ _ _
                                                                 (@Oom.Order.step _ _ q70 q69 _ _ rfl) rfl) q466) q467
                                                               have q470 := Oom.fuse_left _ _ _ _ _ _ q8 q70 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q471 := Oom.fuse_left _ _ _ _ _ _ q470 q69 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q472 := Oom.fuse_cancel _ _ _ _ _ _ q471 q64 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q473 := Oom.fuse_both _ _ _ _ _ _ q472 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q474 := Oom.fuse_right _ _ _ _ _ _ q15 (Oom.V c.dJ) (Int.negSucc 9) (Int.negSucc 9) rfl
                                                               have q475 := Oom.fuse_left _ _ _ _ _ _ q474 q70 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q476 := Oom.fuse_cancel _ _ _ _ _ _ q475 q69 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q477 := Oom.fuse_both _ _ _ _ _ _ q476 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q478 := Oom.fuse_pos _ _ _ _ _ _ q477 rfl rfl rfl true _ q180 q433
                                                               have q479 := Oom.fuse_neg _ _ _ _ _ _ q473 rfl rfl rfl false false q478
                                                               have q480 := Oom.FM.Forward.lift2 _ _ _ q469 q479 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q65 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q8 q64 _ _ (@Eq.refl ℤ
                                                                 (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q414)
                                                               have q481 := Oom.fuse_cancel _ _ _ _ _ _ q15 q64 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                               have q482 := Oom.fuse_both _ _ _ _ _ _ q481 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q483 := Oom.fuse_pos _ _ _ _ _ _ q482 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q480)
                                                               have q484 := Oom.fuse_left _ _ _ _ _ _ q8 q64 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q485 := Oom.fuse_cancel _ _ _ _ _ _ q484 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q486 := Oom.fuse_both _ _ _ _ _ _ q485 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q487 := Oom.fuse_neg _ _ _ _ _ _ q486 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q483
                                                               have q488 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q59 (Oom.dot (Int.ofNat 1) q64 Oom.dotZ)))) _ q465 q487
                                                               have q489 := Oom.fuse_cancel _ _ _ _ _ _ q15 q59 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                               have q490 := Oom.fuse_both _ _ _ _ _ _ q489 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q491 := Oom.fuse_pos _ _ _ _ _ _ q490 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q488)
                                                               have q492 := Oom.fuse_left _ _ _ _ _ _ q8 q59 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q493 := Oom.fuse_cancel _ _ _ _ _ _ q492 q51 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q494 := Oom.fuse_both _ _ _ _ _ _ q493 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q495 := Oom.fuse_neg _ _ _ _ _ _ q494 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q491
                                                               have q500 := Oom.eq_bwd _ _ (@Oom.fcard (Vec (hi c)) Pi.instFintype)
                                                               have q502 := fun (q499 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) q9 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                                 (Oom.eq_le _ _ q500) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q9 q11 _ _ rfl) q499)
                                                               have q504 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (card_vector (hi c)))
                                                               have q506 := fun (q503 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.negSucc 0) q35 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q504
                                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q35 q9 _ _ rfl) q503)
                                                               have q507 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ hi c :))
                                                               have q510 := fun (q508 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (hi c)) (Oom.dot (Int.negSucc 0) (Oom.V (20 * c.dp)) Oom.dotZ)))) =>
                                                                 Oom.Laws.V_le _ _ (Oom.eq_le _ (hi c) (@Eq.refl ℕ (20 * c.dp))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q508)
                                                               have q511 := Oom.fuse_left _ _ _ _ _ _ q54 (Oom.V (20 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q512 := Oom.fuse_cancel _ _ _ _ _ _ q511 (Oom.V (hi c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q513 := Oom.fuse_both _ _ _ _ _ _ q512 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q514 := Oom.fuse_cancel _ _ _ _ _ _ q82 (Oom.V (20 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q515 := Oom.fuse_both _ _ _ _ _ _ q514 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q516 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (20 * c.dp)) _ (@Eq.refl ℕ 20)
                                                               have q517 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (20 * c.dp)) (Oom.dot (Int.negSucc 19) q7 Oom.dotZ))) q516
                                                               have q518 := Oom.fuse_pos _ _ _ _ _ _ q515 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q517
                                                               have q519 := Oom.fuse_neg _ _ _ _ _ _ q513 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q518
                                                               have q520 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q510 q519)
                                                               have q521 := Oom.fuse_cancel _ _ _ _ _ _ q82 (Oom.V (hi c)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q522 := Oom.fuse_both _ _ _ _ _ _ q521 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q523 := Oom.fuse_pos _ _ _ _ _ _ q522 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q520
                                                               have q524 := Oom.fuse_left _ _ _ _ _ _ q54 (Oom.V (hi c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q525 := Oom.fuse_cancel _ _ _ _ _ _ q524 q35 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q526 := Oom.fuse_both _ _ _ _ _ _ q525 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q527 := Oom.fuse_neg _ _ _ _ _ _ q526 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q523
                                                               have q528 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q35 (Oom.dot (Int.negSucc 0) (Oom.V (hi c)) Oom.dotZ)))) _ q507 q527
                                                               have q529 := Oom.fuse_cancel _ _ _ _ _ _ q82 q35 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q530 := Oom.fuse_both _ _ _ _ _ _ q529 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q531 := Oom.fuse_pos _ _ _ _ _ _ q530 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q528)
                                                               have q532 := Oom.fuse_left _ _ _ _ _ _ q54 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q533 := Oom.fuse_cancel _ _ _ _ _ _ q532 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q534 := Oom.fuse_both _ _ _ _ _ _ q533 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q535 := Oom.fuse_neg _ _ _ _ _ _ q534 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q531
                                                               have q536 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q506 q535)
                                                               have q537 := Oom.fuse_cancel _ _ _ _ _ _ q82 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                               have q538 := Oom.fuse_both _ _ _ _ _ _ q537 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                               have q539 := Oom.fuse_pos _ _ _ _ _ _ q538 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q536
                                                               have q540 := Oom.fuse_left _ _ _ _ _ _ q54 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q541 := Oom.fuse_cancel _ _ _ _ _ _ q540 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q542 := Oom.fuse_both _ _ _ _ _ _ q541 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q543 := Oom.fuse_neg _ _ _ _ _ _ q542 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q539
                                                               have q544 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q502 q543)
                                                               have q545 := Oom.fuse_pos _ _ _ _ _ _ q459 rfl rfl rfl true _ Oom.miss_zero q544
                                                               have q546 := Oom.fuse_left _ _ _ _ _ _ q54 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                               have q547 := Oom.fuse_cancel _ _ _ _ _ _ q546 q51 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                               have q548 := Oom.fuse_both _ _ _ _ _ _ q547 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                               have q549 := Oom.fuse_neg _ _ _ _ _ _ q548 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q545
                                                               have q553 := fun (q463 : Nat.lt (Fintype.card (Vec (hi c))) q3) => have q498 := (fun (q496 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q51 (Oom.dot
                                                                 (Int.negSucc 0) q11 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q463) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q11 q51 _ _ rfl) q496) :);
                                                                 have q550 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q498 q549) :); have q551 := (Oom.fuse_pos _ _ _ _ _ _ q454 rfl rfl rfl false _ Oom.miss_zero q550 :);
                                                                 (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q51 (Oom.dot (Int.ofNat 1) q59 Oom.dotZ)))) _
                                                                    (Oom.Laws.L_leRow _ _ q464) q495 q551 :)
                                                               exact Nat.le_antisymm (Nat.le_of_not_gt q462) (Nat.le_of_not_gt q553)))

/-- Index chunk bits by low lane and index within block. -/
def grid : Stripe c × Block c ≃ Fin c.q := Fintype.equivOfCardEq (by (set_option backward.isDefEq.respectTransparency false in
                                                                      let q2 := block c
                                                                      have q3 := @Nat.instNeZeroSucc 1
                                                                      let q4 := Fintype.card (Vec (lo c) × Vec q2)
                                                                      have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                      let q6 := Oom.V c.dp
                                                                      have q7 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 19) (Int.ofNat 20) rfl
                                                                      have q8 := Oom.fuse_right _ _ _ _ _ _ q7 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                      let q9 := Oom.L (Nat.card (Vec (lo c) × Vec q2))
                                                                      have q10 := Oom.fuse_left _ _ _ _ _ _ q8 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      let q11 := Oom.L q4
                                                                      have q12 := Oom.fuse_cancel _ _ _ _ _ _ q10 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q14 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                      have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q6 (Int.ofNat 20) (Int.negSucc 19) rfl
                                                                      have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                      have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      let q20 := Oom.L (Nat.card (Vec (lo c)) * Nat.card (Vec q2))
                                                                      let q21 := Oom.L (Nat.card (Vec q2))
                                                                      let q22 := Oom.L (Nat.card (Vec (lo c)))
                                                                      let q24 := Oom.dot (Int.negSucc 0) q20 Oom.dotZ
                                                                      have q26 := fun (q19 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q20 (Oom.dot (Int.ofNat 1) q21 (Oom.dot (Int.ofNat 1) q22 Oom.dotZ)))))
                                                                        (q23 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q24)) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q20 _ _ _
                                                                        (@Oom.Order.step _ _ q22 q21 _ _ rfl) rfl) q19) q23
                                                                      have q27 := Oom.fuse_left _ _ _ _ _ _ q8 q22 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q28 := Oom.fuse_left _ _ _ _ _ _ q27 q21 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                      have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q20 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q31 := Oom.fuse_both _ _ _ _ _ _ q14 q6 (Int.ofNat 20) (Int.ofNat 2000) (Int.ofNat 2020) rfl
                                                                      have q32 := Oom.fuse_left _ _ _ _ _ _ q31 (Oom.V c.dJ) (Int.negSucc 9) (Int.negSucc 9) rfl
                                                                      have q33 := Oom.fuse_left _ _ _ _ _ _ q32 q22 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q21 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q36 := Oom.fuse_cancel _ _ _ _ _ _ q14 q6 (Int.ofNat 2020) (Int.negSucc 2019) rfl
                                                                      have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                      have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q40 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector (lo c)))
                                                                      have q41 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 2019) (Int.ofNat 2020) rfl
                                                                      have q42 := Oom.fuse_right _ _ _ _ _ _ q41 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                      let q43 := Oom.L (2 ^ lo c)
                                                                      have q44 := Oom.fuse_left _ _ _ _ _ _ q42 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q22 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q47 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ lo c :))
                                                                      let q48 := Oom.V (c.dH - hi c - q2)
                                                                      let q49 := Oom.V (c.dH - hi c)
                                                                      let q50 := Oom.V q2
                                                                      have q51 := Oom.fuse_left _ _ _ _ _ _ q41 q50 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q52 := Oom.fuse_right _ _ _ _ _ _ q51 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                      have q53 := Oom.fuse_left _ _ _ _ _ _ q52 q49 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                      have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 q48 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q56 := Oom.fuse_both _ _ _ _ _ _ q14 q6 (Int.ofNat 2020) (Int.negSucc 19) (Int.ofNat 2000) rfl
                                                                      have q57 := Oom.fuse_left _ _ _ _ _ _ q56 q50 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                      have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 q49 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q63 := fun (q61 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q50 (Oom.dot (Int.negSucc 0) (Oom.V (shield 2000 * c.dp)) Oom.dotZ)))) =>
                                                                        Oom.Laws.V_le _ _ (Oom.eq_le _ q2 (@Eq.refl ℕ (shield 2000 * c.dp))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q50 _ _ rfl) q61)
                                                                      have q64 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 1999) (Int.ofNat 2000) rfl
                                                                      have q65 := Oom.fuse_left _ _ _ _ _ _ q64 (Oom.V (shield 2000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 q50 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q68 := Oom.fuse_cancel _ _ _ _ _ _ q14 q6 (Int.ofNat 2000) (Int.negSucc 1999) rfl
                                                                      have q69 := Oom.fuse_cancel _ _ _ _ _ _ q68 (Oom.V (shield 2000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q71 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 2000 * c.dp)) _ (shield_eq 2000)
                                                                      have q72 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 2000 * c.dp)) (Oom.dot (Int.negSucc 1999) q6 Oom.dotZ))) q71
                                                                      have q73 := Oom.fuse_pos _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q72
                                                                      have q74 := Oom.fuse_neg _ _ _ _ _ _ q67 rfl rfl rfl false false q73
                                                                      have q75 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q63 q74)
                                                                      have q76 := Oom.fuse_cancel _ _ _ _ _ _ q68 q50 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q78 := Oom.fuse_pos _ _ _ _ _ _ q77 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q75
                                                                      let q80 := Oom.V (hi c)
                                                                      let q81 := Oom.V c.dH
                                                                      have q84 := fun (q79 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q49 (Oom.dot (Int.negSucc 0) q80 (Oom.dot (Int.ofNat 1) q81 Oom.dotZ)))))
                                                                        (q82 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q49 Oom.dotZ))) => Oom.Laws.V_sub_up _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                                        (@Oom.Order.ins _ q49 _ _ _ (@Oom.Order.step _ _ q81 q80 _ _ rfl) rfl) q79) q82
                                                                      have q85 := Oom.fuse_left _ _ _ _ _ _ q8 q81 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q86 := Oom.fuse_left _ _ _ _ _ _ q85 q80 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                      have q87 := Oom.fuse_cancel _ _ _ _ _ _ q86 q49 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q88 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q89 := Oom.fuse_left _ _ _ _ _ _ q15 (Oom.V c.dJ) (Int.negSucc 9) (Int.negSucc 9) rfl
                                                                      have q90 := Oom.fuse_left _ _ _ _ _ _ q89 q81 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 q80 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q93 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
                                                                      have q94 := Oom.fuse_right _ _ _ _ _ _ q5 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                      have q95 := Oom.fuse_left _ _ _ _ _ _ q94 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q96 := Oom.fuse_cancel _ _ _ _ _ _ q95 q81 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q98 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                      have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q101 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                                      have q102 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) (Oom.dot (Int.ofNat 10) (Oom.V c.dJ) Oom.dotZ))) q101
                                                                      have q103 := Oom.fuse_pos _ _ _ _ _ _ q100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q102
                                                                      have q104 := Oom.fuse_neg _ _ _ _ _ _ q97 rfl rfl rfl false false q103
                                                                      have q105 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q81 (Oom.dot (Int.ofNat 1) (Oom.V
                                                                        (10 * c.dJ)) Oom.dotZ)))) _ q93 q104
                                                                      have q106 := Oom.fuse_cancel _ _ _ _ _ _ q98 q81 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q107 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q108 := Oom.fuse_pos _ _ _ _ _ _ q107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q105)
                                                                      have q111 := fun (q109 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q80 (Oom.dot (Int.negSucc 0) (Oom.V (20 * c.dp)) Oom.dotZ)))) =>
                                                                        Oom.Laws.V_le _ _ (Oom.eq_le _ (hi c) (@Eq.refl ℕ (20 * c.dp))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q80 _ _ rfl) q109)
                                                                      have q112 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.V (20 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q113 := Oom.fuse_cancel _ _ _ _ _ _ q112 q80 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q115 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V (20 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q117 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (20 * c.dp)) _ (@Eq.refl ℕ 20)
                                                                      have q118 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (20 * c.dp)) (Oom.dot (Int.negSucc 19) q6 Oom.dotZ))) q117
                                                                      have q119 := Oom.fuse_pos _ _ _ _ _ _ q116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q118
                                                                      have q120 := Oom.fuse_neg _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q119
                                                                      have q121 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q111 q120)
                                                                      have q122 := Oom.fuse_pos _ _ _ _ _ _ q92 rfl rfl rfl true _ q108 q121
                                                                      have q123 := Oom.fuse_neg _ _ _ _ _ _ q88 rfl rfl rfl false false q122
                                                                      have q124 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10)
                                                                      have q125 := Oom.fuse_right _ _ _ _ _ _ q124 q6 (Int.negSucc 19) (Int.ofNat 2) rfl
                                                                      have q126 := Oom.fuse_right _ _ _ _ _ _ q125 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 0) rfl
                                                                      have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q129 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999998)
                                                                      have q130 := Oom.fuse_both _ _ _ _ _ _ q129 q6 (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                      have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      let q134 := Oom.V (shield 1000000000000000000 * c.S)
                                                                      have q136 := fun (q133 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q134 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                        (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q134 q6 _ _ rfl) q133)
                                                                      have q137 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                                      have q138 := Oom.fuse_left _ _ _ _ _ _ q137 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                      have q139 := Oom.fuse_cancel _ _ _ _ _ _ q138 q134 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q140 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      have q141 := Oom.fuse_both _ _ _ _ _ _ q139 Oom.dotU (Int.ofNat 0)
                                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q140
                                                                      let q143 := Oom.V (shield 1000000000000000000 * c.dS)
                                                                      have q145 := fun (q142 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q143 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                        (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q143 _ _ _ rfl) q142)
                                                                      let q147 := Oom.V (shield 1000000000000000000 * c.R)
                                                                      have q149 := fun (q146 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q147 Oom.dotZ)))) =>
                                                                        Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q147 _ _ _ rfl) q146)
                                                                      let q151 := Oom.V (shield 1000000000000000000 * c.R0)
                                                                      have q153 := fun (q150 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q151 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                        (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q151 _ _ _ rfl) q150)
                                                                      have q154 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999)
                                                                        (Int.ofNat 0) rfl
                                                                      let q157 := Oom.V (shield 1000000000000000000 * c.M)
                                                                      have q159 := fun (q156 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q157 Oom.dotZ)))) =>
                                                                        Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q157 _ _ _ rfl) q156)
                                                                      have q160 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                      have q164 := fun (q162 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                        (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q162)
                                                                      have q165 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                                      have q166 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ))
                                                                        (And.right q165)
                                                                      have q167 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                      have q169 := Oom.fuse_pos _ _ _ _ _ _ q168 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q166
                                                                      have q170 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q171 := Oom.fuse_cancel _ _ _ _ _ _ q170 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ
                                                                        (Int.ofNat 1000000000000000000))
                                                                      have q173 := Oom.fuse_neg _ _ _ _ _ _ q172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q169
                                                                      have q174 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q164 q173)
                                                                      have q175 := Oom.fuse_pos _ _ _ _ _ _ q161 rfl rfl rfl true _ Oom.miss_zero q174
                                                                      have q176 := Oom.fuse_left _ _ _ _ _ _ q137 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                      have q177 := Oom.fuse_cancel _ _ _ _ _ _ q176 q157 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q178 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                                      have q179 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q178
                                                                      have q180 := Oom.fuse_neg _ _ _ _ _ _ q179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q175
                                                                      have q181 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q157 (Oom.dot (Int.negSucc 999999999999999999)
                                                                        (Oom.V c.M) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q180
                                                                      have q182 := Oom.fuse_cancel _ _ _ _ _ _ q14 q157 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999)
                                                                        (Int.ofNat 0) rfl
                                                                      have q184 := Oom.fuse_pos _ _ _ _ _ _ q183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q181)
                                                                      have q185 := Oom.fuse_left _ _ _ _ _ _ q5 q157 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q186 := Oom.fuse_cancel _ _ _ _ _ _ q185 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999)
                                                                        (Int.ofNat 1000000000000000000000000000000000000) q178
                                                                      have q188 := Oom.fuse_neg _ _ _ _ _ _ q187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q184
                                                                      have q189 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q159 q188)
                                                                      have q190 := Oom.fuse_pos _ _ _ _ _ _ q155 rfl rfl rfl true _ Oom.miss_zero q189
                                                                      have q191 := Oom.fuse_left _ _ _ _ _ _ q137 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                      have q192 := Oom.fuse_cancel _ _ _ _ _ _ q191 q151 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q193 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                      have q194 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                        (Int.ofNat 1000000000000000000000000000000000000) q193
                                                                      have q195 := Oom.fuse_neg _ _ _ _ _ _ q194 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q190
                                                                      have q196 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q151 (Oom.dot (Int.negSucc 999999999999999999)
                                                                        (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q195
                                                                      have q197 := Oom.fuse_cancel _ _ _ _ _ _ q14 q151 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                      have q199 := Oom.fuse_pos _ _ _ _ _ _ q198 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q196)
                                                                      have q200 := Oom.fuse_left _ _ _ _ _ _ q5 q151 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q193
                                                                      have q203 := Oom.fuse_neg _ _ _ _ _ _ q202 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q199
                                                                      have q204 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q153 q203)
                                                                      have q205 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q206 := Oom.fuse_both _ _ _ _ _ _ q205 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                      have q207 := Oom.fuse_pos _ _ _ _ _ _ q206 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q204
                                                                      have q208 := Oom.fuse_left _ _ _ _ _ _ q137 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                      have q209 := Oom.fuse_cancel _ _ _ _ _ _ q208 q147 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q210 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      have q211 := Oom.fuse_both _ _ _ _ _ _ q209 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q210
                                                                      have q212 := Oom.fuse_neg _ _ _ _ _ _ q211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q207
                                                                      have q213 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q147 (Oom.dot (Int.negSucc 999999999999999999)
                                                                        (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q212
                                                                      have q214 := Oom.fuse_cancel _ _ _ _ _ _ q14 q147 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                      have q216 := Oom.fuse_pos _ _ _ _ _ _ q215 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q213)
                                                                      have q217 := Oom.fuse_left _ _ _ _ _ _ q5 q147 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q218 := Oom.fuse_cancel _ _ _ _ _ _ q217 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q210
                                                                      have q220 := Oom.fuse_neg _ _ _ _ _ _ q219 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q216
                                                                      have q221 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q149 q220)
                                                                      have q222 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q223 := Oom.fuse_both _ _ _ _ _ _ q222 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                      have q224 := Oom.fuse_pos _ _ _ _ _ _ q223 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q221
                                                                      have q225 := Oom.fuse_left _ _ _ _ _ _ q137 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                      have q226 := Oom.fuse_cancel _ _ _ _ _ _ q225 q143 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q227 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      have q228 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.ofNat 0)
                                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q227
                                                                      have q229 := Oom.fuse_neg _ _ _ _ _ _ q228 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q224
                                                                      have q230 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q143 (Oom.dot (Int.negSucc 999999999999999999)
                                                                        (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q229
                                                                      have q231 := Oom.fuse_cancel _ _ _ _ _ _ q14 q143 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q232 := Oom.fuse_both _ _ _ _ _ _ q231 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                      have q233 := Oom.fuse_pos _ _ _ _ _ _ q232 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q230)
                                                                      have q234 := Oom.fuse_left _ _ _ _ _ _ q5 q143 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q235 := Oom.fuse_cancel _ _ _ _ _ _ q234 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q236 := Oom.fuse_both _ _ _ _ _ _ q235 Oom.dotU (Int.ofNat 0)
                                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q227
                                                                      have q237 := Oom.fuse_neg _ _ _ _ _ _ q236 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q233
                                                                      have q238 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q145 q237)
                                                                      have q239 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                      have q241 := Oom.fuse_pos _ _ _ _ _ _ q240 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q238
                                                                      have q242 := Oom.fuse_neg _ _ _ _ _ _ q141 rfl rfl rfl false false q241
                                                                      have q243 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q134 (Oom.dot (Int.negSucc 999999999999999999)
                                                                        (Oom.V c.S) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q242
                                                                      have q244 := Oom.fuse_cancel _ _ _ _ _ _ q14 q134 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU
                                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                      have q246 := Oom.fuse_pos _ _ _ _ _ _ q245 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q243)
                                                                      have q247 := Oom.fuse_left _ _ _ _ _ _ q5 q134 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q248 := Oom.fuse_cancel _ _ _ _ _ _ q247 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q249 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.ofNat 0)
                                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q140
                                                                      have q250 := Oom.fuse_neg _ _ _ _ _ _ q249 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q246
                                                                      have q251 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q136 q250)
                                                                      have q252 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1)
                                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      have q253 := Oom.fuse_cancel _ _ _ _ _ _ q252 q6 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q254 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                      have q255 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.ofNat 0)
                                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q254
                                                                      have q256 := Oom.fuse_pos _ _ _ _ _ _ q255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q251
                                                                      have q259 := fun (q257 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                        (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q257)
                                                                      have q260 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                      have q261 := Oom.fuse_left _ _ _ _ _ _ q260 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q262 := Oom.fuse_cancel _ _ _ _ _ _ q261 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q264 := Oom.fuse_cancel _ _ _ _ _ _ q14 q6 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                                      have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q267 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot
                                                                        (Int.negSucc 999999999999999999) q6 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                                      have q268 := Oom.fuse_pos _ _ _ _ _ _ q266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q267
                                                                      have q269 := Oom.fuse_neg _ _ _ _ _ _ q263 rfl rfl rfl false false q268
                                                                      have q270 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q259 q269)
                                                                      have q271 := Oom.fuse_pos _ _ _ _ _ _ q132 rfl rfl rfl true _ q256 q270
                                                                      have q272 := Oom.fuse_neg _ _ _ _ _ _ q128 rfl rfl rfl false false q271
                                                                      have q273 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q84 q123 q272)
                                                                      have q274 := Oom.fuse_pos _ _ _ _ _ _ q60 rfl rfl rfl true _ q78 q273
                                                                      have q275 := Oom.fuse_neg _ _ _ _ _ _ q55 rfl rfl rfl false false q274
                                                                      have q276 := Oom.fuse_right _ _ _ _ _ _ q124 q6 (Int.negSucc 2019) (Int.ofNat 202) rfl
                                                                      have q277 := Oom.fuse_right _ _ _ _ _ _ q276 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 0) rfl
                                                                      have q278 := Oom.fuse_cancel _ _ _ _ _ _ q277 q48 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q280 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999798)
                                                                      have q281 := Oom.fuse_both _ _ _ _ _ _ q280 q6 (Int.ofNat 202) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                      have q282 := Oom.fuse_cancel _ _ _ _ _ _ q281 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q284 := Oom.fuse_pos _ _ _ _ _ _ q283 rfl rfl rfl true _ q256 q270
                                                                      have q285 := Oom.fuse_neg _ _ _ _ _ _ q279 rfl rfl rfl false false q284
                                                                      let q286 := Oom.dot (Int.negSucc 0) q48 Oom.dotZ
                                                                      have q287 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q48 (Oom.dot (Int.ofNat 1) q49 (Oom.dot
                                                                        (Int.negSucc 0) q50 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q286)) _ (@Oom.Laws.V_sub_up _ q2 _ rfl) q275 q285
                                                                      have q288 := Oom.fuse_cancel _ _ _ _ _ _ q37 q48 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q290 := Oom.fuse_pos _ _ _ _ _ _ q289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q287)
                                                                      let q291 := Oom.V (lo c)
                                                                      have q292 := Oom.fuse_left _ _ _ _ _ _ q42 q48 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q293 := Oom.fuse_cancel _ _ _ _ _ _ q292 q291 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q294 := Oom.fuse_both _ _ _ _ _ _ q293 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q295 := Oom.fuse_neg _ _ _ _ _ _ q294 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q290
                                                                      have q296 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q291 (Oom.dot (Int.ofNat 1) q48 Oom.dotZ)))) _
                                                                        (@Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl)) q295
                                                                      have q297 := Oom.fuse_cancel _ _ _ _ _ _ q37 q291 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q298 := Oom.fuse_both _ _ _ _ _ _ q297 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q299 := Oom.fuse_pos _ _ _ _ _ _ q298 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q296)
                                                                      have q300 := Oom.fuse_left _ _ _ _ _ _ q42 q291 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q301 := Oom.fuse_cancel _ _ _ _ _ _ q300 q43 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q302 := Oom.fuse_both _ _ _ _ _ _ q301 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q303 := Oom.fuse_neg _ _ _ _ _ _ q302 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q299
                                                                      have q304 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 (Oom.dot (Int.ofNat 1) q291 Oom.dotZ)))) _ q47 q303
                                                                      have q305 := Oom.fuse_cancel _ _ _ _ _ _ q37 q43 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q306 := Oom.fuse_both _ _ _ _ _ _ q305 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q307 := Oom.fuse_pos _ _ _ _ _ _ q306 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q304)
                                                                      have q308 := Oom.fuse_neg _ _ _ _ _ _ q46 rfl rfl rfl false false q307
                                                                      have q309 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q22 (Oom.dot (Int.ofNat 1) q43 Oom.dotZ)))) _ q40 q308
                                                                      have q310 := Oom.fuse_pos _ _ _ _ _ _ q39 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q309)
                                                                      have q311 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector q2))
                                                                      have q312 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 2000) (Int.negSucc 1999) rfl
                                                                      let q313 := Oom.L (2 ^ q2)
                                                                      have q314 := Oom.fuse_left _ _ _ _ _ _ q312 q313 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q315 := Oom.fuse_cancel _ _ _ _ _ _ q314 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q316 := Oom.fuse_both _ _ _ _ _ _ q315 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q317 := Oom.Laws.V_le _ _ (Oom.eq_le q2 _ (@Eq.refl ℕ (shield 2000 * c.dp)))
                                                                      have q318 := Oom.fuse_cancel _ _ _ _ _ _ q14 q6 (Int.negSucc 1999) (Int.ofNat 2000) rfl
                                                                      have q319 := Oom.fuse_cancel _ _ _ _ _ _ q318 (Oom.V (shield 2000 * c.dp)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q321 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (shield 2000 * c.dp)) _ (shield_eq 2000)
                                                                      have q322 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 2000 * c.dp)) (Oom.dot (Int.ofNat 2000) q6 Oom.dotZ))) q321
                                                                      have q323 := Oom.fuse_pos _ _ _ _ _ _ q320 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q322
                                                                      have q324 := Oom.fuse_left _ _ _ _ _ _ q312 (Oom.V (shield 2000 * c.dp)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q325 := Oom.fuse_cancel _ _ _ _ _ _ q324 q50 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q326 := Oom.fuse_both _ _ _ _ _ _ q325 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q327 := Oom.fuse_neg _ _ _ _ _ _ q326 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q323
                                                                      have q328 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q50 (Oom.dot (Int.ofNat 1) (Oom.V
                                                                        (shield 2000 * c.dp)) Oom.dotZ)))) _ q317 q327
                                                                      have q329 := Oom.fuse_cancel _ _ _ _ _ _ q318 q50 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q330 := Oom.fuse_both _ _ _ _ _ _ q329 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q331 := Oom.fuse_pos _ _ _ _ _ _ q330 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q328)
                                                                      have q332 := Oom.fuse_left _ _ _ _ _ _ q312 q50 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q333 := Oom.fuse_cancel _ _ _ _ _ _ q332 q313 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q334 := Oom.fuse_both _ _ _ _ _ _ q333 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q335 := Oom.fuse_neg _ _ _ _ _ _ q334 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q331
                                                                      have q336 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q313 (Oom.dot (Int.ofNat 1) q50 Oom.dotZ)))) _
                                                                        (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ q2 :))) q335
                                                                      have q337 := Oom.fuse_cancel _ _ _ _ _ _ q318 q313 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q339 := Oom.fuse_pos _ _ _ _ _ _ q338 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q336)
                                                                      have q340 := Oom.fuse_neg _ _ _ _ _ _ q316 rfl rfl rfl false false q339
                                                                      have q341 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q21 (Oom.dot (Int.ofNat 1) q313 Oom.dotZ)))) _ q311 q340
                                                                      have q342 := Oom.fuse_pos _ _ _ _ _ _ q35 rfl rfl rfl true _ q310 (Oom.FM.Forward.toHolds _ _ q341)
                                                                      have q343 := Oom.fuse_neg _ _ _ _ _ _ q30 rfl rfl rfl false false q342
                                                                      have q344 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
                                                                      have q345 := Oom.fuse_both _ _ _ _ _ _ q344 q6 (Int.ofNat 20) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999979) rfl
                                                                      have q346 := Oom.fuse_cancel _ _ _ _ _ _ q345 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 1) rfl
                                                                      have q347 := Oom.fuse_both _ _ _ _ _ _ q346 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                      have q348 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980)
                                                                        (Int.ofNat 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                      have q349 := Oom.fuse_cancel _ _ _ _ _ _ q348 q6 (Int.negSucc 9999999999999999979) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q350 := @Eq.refl ℤ (Int.negSucc 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      have q351 := Oom.fuse_both _ _ _ _ _ _ q349 Oom.dotU (Int.negSucc 0)
                                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q350
                                                                      have q352 := Oom.fuse_pos _ _ _ _ _ _ q351 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q251
                                                                      have q353 := Oom.fuse_pos _ _ _ _ _ _ q347 rfl rfl rfl true _ q352 q270
                                                                      have q354 := Oom.fuse_cancel _ _ _ _ _ _ q8 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q355 := Oom.fuse_both _ _ _ _ _ _ q354 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                      have q356 := Oom.fuse_neg _ _ _ _ _ _ q355 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q353
                                                                      have q357 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q26 q343 q356)
                                                                      have q358 := Oom.fuse_cancel _ _ _ _ _ _ q16 q20 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q359 := Oom.fuse_both _ _ _ _ _ _ q358 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q360 := Oom.fuse_pos _ _ _ _ _ _ q359 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q357
                                                                      have q361 := Oom.fuse_left _ _ _ _ _ _ q8 q20 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q362 := Oom.fuse_cancel _ _ _ _ _ _ q361 q9 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q363 := Oom.fuse_both _ _ _ _ _ _ q362 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q364 := Oom.fuse_neg _ _ _ _ _ _ q363 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q360
                                                                      have q365 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q9 (Oom.dot (Int.ofNat 1) q20 Oom.dotZ)))) _
                                                                        (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Nat.card_prod _ _))) q364
                                                                      have q366 := Oom.fuse_pos _ _ _ _ _ _ q18 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q365)
                                                                      have q367 := Oom.fuse_neg _ _ _ _ _ _ q13 rfl rfl rfl false false q366
                                                                      have q368 := Oom.fuse_cancel _ _ _ _ _ _ q14 q6 (Int.negSucc 19) (Int.ofNat 20) rfl
                                                                      have q369 := Oom.fuse_cancel _ _ _ _ _ _ q368 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                      have q370 := Oom.fuse_cancel _ _ _ _ _ _ q369 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q371 := Oom.fuse_both _ _ _ _ _ _ q370 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      let q373 := Oom.L (Fintype.card (Fin c.q))
                                                                      have q376 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 20) (Int.negSucc 19) rfl
                                                                      have q377 := Oom.fuse_right _ _ _ _ _ _ q376 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                      have q378 := Oom.fuse_left _ _ _ _ _ _ q377 q373 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q379 := Oom.fuse_cancel _ _ _ _ _ _ q378 q11 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q380 := Oom.fuse_both _ _ _ _ _ _ q379 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      let q382 := Oom.L (Nat.card (Fin c.q))
                                                                      have q383 := Oom.eq_bwd _ _ (@Oom.fcard (Fin c.q) (Fin.fintype c.q))
                                                                      have q385 := fun (q381 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q373 (Oom.dot (Int.negSucc 0) q382 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                                        (Oom.eq_le _ _ q383) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q382 q373 _ _ rfl) q381)
                                                                      have q387 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (Nat.card_fin c.q))
                                                                      have q389 := fun (q386 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q382 (Oom.dot (Int.negSucc 0) (Oom.L c.q) Oom.dotZ)))) =>
                                                                        Oom.Laws.L_leRow _ _ q387 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q382 _ _ rfl) q386)
                                                                      let q391 := Oom.L (c.H / c.p ^ 20)
                                                                      let q392 := Oom.dot (Int.negSucc 0) q391 Oom.dotZ
                                                                      have q394 := fun (q390 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.q) q392))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                                                        (Scale.q_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q391 _ _ q392 rfl) q390)
                                                                      have q395 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                                                      have q396 := Oom.binary_eq _ _ (Scale.H_eq c) (Binary.pow c.dH q395)
                                                                      have q397 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q395)
                                                                      have q398 := Oom.Laws.L_div_exact _ _ _ rfl q396 (Binary.pow 20 q397)
                                                                      let q399 := Oom.L c.H
                                                                      let q400 := Oom.L (c.p ^ 20)
                                                                      have q401 := Oom.fuse_left _ _ _ _ _ _ q376 q400 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q402 := Oom.fuse_right _ _ _ _ _ _ q401 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                      have q403 := Oom.fuse_left _ _ _ _ _ _ q402 q399 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                      have q404 := Oom.fuse_cancel _ _ _ _ _ _ q403 q391 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q405 := Oom.fuse_both _ _ _ _ _ _ q404 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q406 := Oom.fuse_left _ _ _ _ _ _ q14 q6 (Int.negSucc 19) (Int.negSucc 19) rfl
                                                                      have q407 := Oom.fuse_left _ _ _ _ _ _ q406 q400 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q408 := Oom.fuse_cancel _ _ _ _ _ _ q407 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                      have q409 := Oom.fuse_cancel _ _ _ _ _ _ q408 q399 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q410 := Oom.fuse_both _ _ _ _ _ _ q409 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q411 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ 20 :)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                                                      have q412 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20)
                                                                      have q413 := Oom.fuse_right _ _ _ _ _ _ q412 q6 (Int.ofNat 20) (Int.negSucc 0) rfl
                                                                      have q414 := Oom.fuse_left _ _ _ _ _ _ q413 (Oom.L c.p) (Int.ofNat 20) (Int.ofNat 1) rfl
                                                                      have q415 := Oom.fuse_cancel _ _ _ _ _ _ q414 q400 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q417 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                                                      have q418 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q419 := Oom.fuse_left _ _ _ _ _ _ q418 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q420 := Oom.fuse_cancel _ _ _ _ _ _ q419 (Oom.L c.p) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q421 := Oom.fuse_both _ _ _ _ _ _ q420 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q422 := Oom.fuse_cancel _ _ _ _ _ _ q14 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q423 := Oom.fuse_cancel _ _ _ _ _ _ q422 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q424 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q425 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                                                      have q426 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q6 Oom.dotZ)) :) q425
                                                                      have q427 := Oom.fuse_pos _ _ _ _ _ _ q424 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q426
                                                                      have q428 := Oom.fuse_neg _ _ _ _ _ _ q421 rfl rfl rfl false false q427
                                                                      have q429 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.p) (Oom.dot (Int.ofNat 1) (Oom.L
                                                                        (2 ^ c.dp)) Oom.dotZ))) :) _ q417 q428
                                                                      have q430 := Oom.fuse_cancel _ _ _ _ _ _ q422 (Oom.L c.p) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q431 := Oom.fuse_both _ _ _ _ _ _ q430 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q432 := Oom.fuse_pos _ _ _ _ _ _ q431 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q429)
                                                                      have q433 := Oom.fuse_neg _ _ _ _ _ _ q416 rfl rfl rfl false false q432
                                                                      have q434 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20)
                                                                        (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                      have q435 := Oom.fuse_cancel _ _ _ _ _ _ q434 q6 (Int.negSucc 19) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q436 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      have q437 := Oom.fuse_both _ _ _ _ _ _ q435 Oom.dotU (Int.negSucc 0)
                                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q436
                                                                      have q438 := Oom.fuse_pos _ _ _ _ _ _ q437 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q251
                                                                      have q439 := Oom.fuse_cancel _ _ _ _ _ _ q376 q400 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q440 := Oom.fuse_both _ _ _ _ _ _ q439 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                      have q441 := Oom.fuse_neg _ _ _ _ _ _ q440 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q438
                                                                      let q442 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q400 Oom.dotZ)
                                                                      have q443 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q400 (Oom.dot (Int.ofNat 20) (Oom.L c.p) Oom.dotZ))))
                                                                        (Oom.Miss false q442) _ q411 q433 q441
                                                                      have q444 := Oom.fuse_cancel _ _ _ _ _ _ q368 q400 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q445 := Oom.fuse_both _ _ _ _ _ _ q444 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q446 := Oom.fuse_pos _ _ _ _ _ _ q445 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q443)
                                                                      let q448 := Oom.L (2 ^ c.dH)
                                                                      have q450 := fun (q447 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q399 (Oom.dot (Int.negSucc 0) q448 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                                        (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q448 q399 _ _ rfl) q447)
                                                                      have q451 := Oom.fuse_right _ _ _ _ _ _ q5 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                      have q452 := Oom.fuse_left _ _ _ _ _ _ q451 q448 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q453 := Oom.fuse_cancel _ _ _ _ _ _ q452 q399 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q454 := Oom.fuse_both _ _ _ _ _ _ q453 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q455 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH :))
                                                                      have q458 := fun (q456 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q81 (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) Oom.dotZ)))) =>
                                                                        Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q81 _ _ rfl) q456)
                                                                      have q459 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                      have q460 := Oom.fuse_cancel _ _ _ _ _ _ q459 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q462 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                                      have q463 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (10 * c.dJ)) (Oom.dot (Int.negSucc 9) (Oom.V c.dJ) Oom.dotZ))) q462
                                                                      have q464 := Oom.fuse_pos _ _ _ _ _ _ q461 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q463
                                                                      have q465 := Oom.fuse_left _ _ _ _ _ _ q451 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q466 := Oom.fuse_cancel _ _ _ _ _ _ q465 q81 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q467 := Oom.fuse_both _ _ _ _ _ _ q466 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q468 := Oom.fuse_neg _ _ _ _ _ _ q467 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q464
                                                                      have q469 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q458 q468)
                                                                      have q470 := Oom.fuse_cancel _ _ _ _ _ _ q459 q81 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q471 := Oom.fuse_both _ _ _ _ _ _ q470 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q472 := Oom.fuse_pos _ _ _ _ _ _ q471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q469
                                                                      have q473 := Oom.fuse_left _ _ _ _ _ _ q451 q81 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q474 := Oom.fuse_cancel _ _ _ _ _ _ q473 q448 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q475 := Oom.fuse_both _ _ _ _ _ _ q474 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q476 := Oom.fuse_neg _ _ _ _ _ _ q475 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q472
                                                                      have q477 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q448 (Oom.dot (Int.negSucc 0) q81 Oom.dotZ)))) _ q455 q476
                                                                      have q478 := Oom.fuse_cancel _ _ _ _ _ _ q459 q448 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q479 := Oom.fuse_both _ _ _ _ _ _ q478 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q480 := Oom.fuse_pos _ _ _ _ _ _ q479 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q477)
                                                                      have q481 := Oom.fuse_neg _ _ _ _ _ _ q454 rfl rfl rfl false false q480
                                                                      have q482 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q450 q481)
                                                                      have q483 := Oom.fuse_pos _ _ _ _ _ _ q410 rfl rfl rfl true _ q446 q482
                                                                      have q484 := Oom.fuse_neg _ _ _ _ _ _ q405 rfl rfl rfl false false q483
                                                                      have q485 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ 20 :)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                                                      have q486 := Oom.fuse_right _ _ _ _ _ _ q412 q6 (Int.negSucc 19) (Int.ofNat 1) rfl
                                                                      have q487 := Oom.fuse_left _ _ _ _ _ _ q486 (Oom.L c.p) (Int.negSucc 19) (Int.negSucc 0) rfl
                                                                      have q488 := Oom.fuse_cancel _ _ _ _ _ _ q487 q400 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q489 := Oom.fuse_both _ _ _ _ _ _ q488 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q492 := fun (q490 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) =>
                                                                        Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q490)
                                                                      have q493 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q494 := Oom.fuse_left _ _ _ _ _ _ q493 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q495 := Oom.fuse_cancel _ _ _ _ _ _ q494 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q496 := Oom.fuse_both _ _ _ _ _ _ q495 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q497 := Oom.fuse_cancel _ _ _ _ _ _ q14 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q498 := Oom.fuse_cancel _ _ _ _ _ _ q497 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q499 := Oom.fuse_both _ _ _ _ _ _ q498 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q500 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                                                      have q501 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q6 Oom.dotZ)) :) q500
                                                                      have q502 := Oom.fuse_pos _ _ _ _ _ _ q499 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q501
                                                                      have q503 := Oom.fuse_neg _ _ _ _ _ _ q496 rfl rfl rfl false false q502
                                                                      have q504 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q492 q503)
                                                                      have q505 := Oom.fuse_cancel _ _ _ _ _ _ q497 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q506 := Oom.fuse_both _ _ _ _ _ _ q505 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q507 := Oom.fuse_pos _ _ _ _ _ _ q506 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q504
                                                                      have q508 := Oom.fuse_neg _ _ _ _ _ _ q489 rfl rfl rfl false false q507
                                                                      have q509 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q400 (Oom.dot (Int.negSucc 19)
                                                                        (Oom.L c.p) Oom.dotZ)))) _ q485 q508
                                                                      have q510 := Oom.fuse_right _ _ _ _ _ _ q14 q6 (Int.negSucc 19) (Int.negSucc 19) rfl
                                                                      have q511 := Oom.fuse_cancel _ _ _ _ _ _ q510 q400 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q512 := Oom.fuse_both _ _ _ _ _ _ q511 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                      have q513 := Oom.fuse_pos _ _ _ _ _ _ q437 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q251
                                                                      have q514 := Oom.fuse_pos _ _ _ _ _ _ q512 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q513 (Oom.FM.Forward.toHolds _ _ q509)
                                                                      let q515 := Oom.dot (Int.negSucc 9) (Oom.V c.dJ) (Oom.dot (Int.ofNat 20) q6 Oom.dotZ)
                                                                      have q516 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q391 q515))) _ q514
                                                                      have q517 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q391 (Oom.dot (Int.negSucc 0) q399 (Oom.dot
                                                                        (Int.ofNat 1) q400 Oom.dotZ))))) (Oom.Miss false q442) _ q398 q484 q516
                                                                      have q518 := Oom.fuse_cancel _ _ _ _ _ _ q369 q391 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q519 := Oom.fuse_both _ _ _ _ _ _ q518 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q520 := Oom.fuse_pos _ _ _ _ _ _ q519 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q517)
                                                                      have q521 := Oom.fuse_left _ _ _ _ _ _ q377 q391 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q522 := Oom.fuse_cancel _ _ _ _ _ _ q521 (Oom.L c.q) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q523 := Oom.fuse_both _ _ _ _ _ _ q522 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q524 := Oom.fuse_neg _ _ _ _ _ _ q523 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q520
                                                                      have q525 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q394 q524)
                                                                      have q526 := Oom.fuse_cancel _ _ _ _ _ _ q369 (Oom.L c.q) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q527 := Oom.fuse_both _ _ _ _ _ _ q526 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q528 := Oom.fuse_pos _ _ _ _ _ _ q527 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q525
                                                                      have q529 := Oom.fuse_left _ _ _ _ _ _ q377 (Oom.L c.q) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q530 := Oom.fuse_cancel _ _ _ _ _ _ q529 q382 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q531 := Oom.fuse_both _ _ _ _ _ _ q530 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q532 := Oom.fuse_neg _ _ _ _ _ _ q531 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q528
                                                                      have q533 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q389 q532)
                                                                      have q534 := Oom.fuse_cancel _ _ _ _ _ _ q369 q382 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q535 := Oom.fuse_both _ _ _ _ _ _ q534 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q536 := Oom.fuse_pos _ _ _ _ _ _ q535 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q533
                                                                      have q537 := Oom.fuse_left _ _ _ _ _ _ q377 q382 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q538 := Oom.fuse_cancel _ _ _ _ _ _ q537 q373 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q539 := Oom.fuse_both _ _ _ _ _ _ q538 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q540 := Oom.fuse_neg _ _ _ _ _ _ q539 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q536
                                                                      have q541 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q385 q540)
                                                                      have q542 := Oom.fuse_cancel _ _ _ _ _ _ q369 q373 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q543 := Oom.fuse_both _ _ _ _ _ _ q542 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q544 := Oom.fuse_pos _ _ _ _ _ _ q543 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q541
                                                                      have q545 := Oom.fuse_neg _ _ _ _ _ _ q380 rfl rfl rfl true true q544
                                                                      have q549 := fun (q1 : Nat.lt (Fintype.card (Fin c.q)) q4) => have q375 := (fun (q372 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot
                                                                        (Int.negSucc 0) q373 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q373 q11 _ _ rfl) q372) :);
                                                                        have q546 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q375 q545) :); have q547 := (Oom.fuse_pos _ _ _ _ _ _ q371 rfl rfl rfl false _ Oom.miss_zero q546 :);
                                                                        (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q11 (Oom.dot (Int.ofNat 1) q9 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q4 _
                                                                           (@Oom.eq_le q4 _ (@Oom.fcard _ _))) q367 q547 :)
                                                                      have q551 := Oom.eq_le _ _ (@Oom.fcard (Fin c.q) (Fin.fintype c.q))
                                                                      have q552 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin c.q))
                                                                      have q553 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.q_eq c))
                                                                      have q556 := Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.H / c.p ^ 20 :))
                                                                      have q558 := fun (q554 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q391 (Oom.dot (Int.negSucc 0) q400 (Oom.dot
                                                                        (Int.ofNat 1) q399 Oom.dotZ))))) (q555 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q392)) => And.left q556 (@Oom.Order.restore _ _ _ _
                                                                        (@Oom.Order.ins _ q391 _ _ _ (@Oom.Order.step _ _ q399 q400 _ _ rfl) rfl) q554) q555
                                                                      have q559 := Oom.fuse_left _ _ _ _ _ _ q8 q399 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q560 := Oom.fuse_left _ _ _ _ _ _ q559 q400 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                      have q561 := Oom.fuse_cancel _ _ _ _ _ _ q560 q391 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q562 := Oom.fuse_both _ _ _ _ _ _ q561 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q563 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.H_eq c))
                                                                      have q564 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dH :))
                                                                      have q565 := Oom.fuse_left _ _ _ _ _ _ q94 q81 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q566 := Oom.fuse_cancel _ _ _ _ _ _ q565 q448 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q567 := Oom.fuse_both _ _ _ _ _ _ q566 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q568 := Oom.fuse_neg _ _ _ _ _ _ q567 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q108
                                                                      have q569 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q448 (Oom.dot (Int.ofNat 1) q81 Oom.dotZ)))) _ q564 q568
                                                                      have q570 := Oom.fuse_cancel _ _ _ _ _ _ q98 q448 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q571 := Oom.fuse_both _ _ _ _ _ _ q570 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q572 := Oom.fuse_pos _ _ _ _ _ _ q571 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q569)
                                                                      have q573 := Oom.fuse_left _ _ _ _ _ _ q94 q448 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q574 := Oom.fuse_cancel _ _ _ _ _ _ q573 q399 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q575 := Oom.fuse_both _ _ _ _ _ _ q574 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q576 := Oom.fuse_neg _ _ _ _ _ _ q575 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q572
                                                                      have q577 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q399 (Oom.dot (Int.ofNat 1) q448 Oom.dotZ)))) _ q563 q576
                                                                      have q578 := Oom.fuse_cancel _ _ _ _ _ _ q98 q399 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q579 := Oom.fuse_both _ _ _ _ _ _ q578 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q580 := Oom.fuse_pos _ _ _ _ _ _ q579 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q577)
                                                                      have q581 := Oom.fuse_left _ _ _ _ _ _ q89 q399 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q582 := Oom.fuse_cancel _ _ _ _ _ _ q581 q400 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q583 := Oom.fuse_both _ _ _ _ _ _ q582 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q584 := Oom.fuse_pos _ _ _ _ _ _ q583 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q580 (Oom.FM.Forward.toHolds _ _ q509)
                                                                      have q585 := Oom.fuse_neg _ _ _ _ _ _ q562 rfl rfl rfl false false q584
                                                                      have q586 := Oom.FM.Forward.lift2 _ _ _ q558 q585 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q392 _ q515 (@Oom.fuse_cancel _ _ _ _ _ q515 q8 q391 _ _ (@Eq.refl ℤ
                                                                        (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q353)
                                                                      have q587 := Oom.fuse_cancel _ _ _ _ _ _ q16 q391 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q588 := Oom.fuse_both _ _ _ _ _ _ q587 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q589 := Oom.fuse_pos _ _ _ _ _ _ q588 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q586)
                                                                      have q590 := Oom.fuse_left _ _ _ _ _ _ q8 q391 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q591 := Oom.fuse_cancel _ _ _ _ _ _ q590 (Oom.L c.q) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q592 := Oom.fuse_both _ _ _ _ _ _ q591 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q593 := Oom.fuse_neg _ _ _ _ _ _ q592 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q589
                                                                      have q594 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.q) (Oom.dot
                                                                        (Int.ofNat 1) q391 Oom.dotZ)))) _ q553 q593
                                                                      have q595 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L c.q) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q596 := Oom.fuse_both _ _ _ _ _ _ q595 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q597 := Oom.fuse_pos _ _ _ _ _ _ q596 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q594)
                                                                      have q598 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L c.q) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q599 := Oom.fuse_cancel _ _ _ _ _ _ q598 q382 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q600 := Oom.fuse_both _ _ _ _ _ _ q599 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q601 := Oom.fuse_neg _ _ _ _ _ _ q600 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q597
                                                                      have q602 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q382 (Oom.dot (Int.ofNat 1)
                                                                        (Oom.L c.q) Oom.dotZ)))) _ q552 q601
                                                                      have q603 := Oom.fuse_cancel _ _ _ _ _ _ q16 q382 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q604 := Oom.fuse_both _ _ _ _ _ _ q603 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q605 := Oom.fuse_pos _ _ _ _ _ _ q604 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q602)
                                                                      have q606 := Oom.fuse_left _ _ _ _ _ _ q8 q382 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q607 := Oom.fuse_cancel _ _ _ _ _ _ q606 q373 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q608 := Oom.fuse_both _ _ _ _ _ _ q607 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q609 := Oom.fuse_neg _ _ _ _ _ _ q608 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q605
                                                                      have q615 := fun (q613 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) q9 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                                        (@Oom.eq_le _ q4 (@Oom.eq_bwd _ q4 (@Oom.fcard _ _))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q9 q11 _ _ rfl) q613)
                                                                      have q618 := fun (q616 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 q24))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _
                                                                        (@Nat.card_prod _ _))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q20 q9 _ q24 rfl) q616)
                                                                      let q620 := Oom.dot (Int.negSucc 0) q22 Oom.dotZ
                                                                      have q624 := fun (q619 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q20 (Oom.dot (Int.negSucc 0) q21 q620)))) (q621 : Oom.Miss false (Oom.dot
                                                                        (Int.negSucc 0) Oom.dotU q620)) (q622 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q21 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q20 _ _ _ (@Oom.Order.step _ _ q22 q21 _ q620 rfl) rfl) q619) q621 q622
                                                                      have q625 := Oom.fuse_left _ _ _ _ _ _ q377 q22 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q626 := Oom.fuse_left _ _ _ _ _ _ q625 q21 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                      have q627 := Oom.fuse_cancel _ _ _ _ _ _ q626 q20 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q628 := Oom.fuse_both _ _ _ _ _ _ q627 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q629 := Oom.fuse_both _ _ _ _ _ _ q14 q6 (Int.negSucc 19) (Int.negSucc 1999) (Int.negSucc 2019) rfl
                                                                      have q630 := Oom.fuse_left _ _ _ _ _ _ q629 (Oom.V c.dJ) (Int.ofNat 10) (Int.ofNat 10) rfl
                                                                      have q631 := Oom.fuse_left _ _ _ _ _ _ q630 q22 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q632 := Oom.fuse_cancel _ _ _ _ _ _ q631 q21 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q633 := Oom.fuse_both _ _ _ _ _ _ q632 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q634 := Oom.fuse_cancel _ _ _ _ _ _ q14 q6 (Int.negSucc 2019) (Int.ofNat 2020) rfl
                                                                      have q635 := Oom.fuse_cancel _ _ _ _ _ _ q634 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                      have q636 := Oom.fuse_cancel _ _ _ _ _ _ q635 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q637 := Oom.fuse_both _ _ _ _ _ _ q636 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q639 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (card_vector (lo c)))
                                                                      have q641 := fun (q638 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q22 (Oom.dot (Int.negSucc 0) q43 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q639
                                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q43 q22 _ _ rfl) q638)
                                                                      have q642 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 2020) (Int.negSucc 2019) rfl
                                                                      have q643 := Oom.fuse_right _ _ _ _ _ _ q642 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                      have q644 := Oom.fuse_left _ _ _ _ _ _ q643 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q645 := Oom.fuse_cancel _ _ _ _ _ _ q644 q22 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q646 := Oom.fuse_both _ _ _ _ _ _ q645 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q647 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ lo c :))
                                                                      have q650 := fun (q648 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q291 q286))) => Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl)
                                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q48 q291 _ q286 rfl) q648)
                                                                      have q651 := Oom.fuse_left _ _ _ _ _ _ q642 q50 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q652 := Oom.fuse_right _ _ _ _ _ _ q651 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                                      have q653 := Oom.fuse_left _ _ _ _ _ _ q652 q49 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                      have q654 := Oom.fuse_cancel _ _ _ _ _ _ q653 q48 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q655 := Oom.fuse_both _ _ _ _ _ _ q654 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q656 := Oom.fuse_both _ _ _ _ _ _ q14 q6 (Int.negSucc 2019) (Int.ofNat 20) (Int.negSucc 1999) rfl
                                                                      have q657 := Oom.fuse_left _ _ _ _ _ _ q656 q50 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q658 := Oom.fuse_cancel _ _ _ _ _ _ q657 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                                      have q659 := Oom.fuse_cancel _ _ _ _ _ _ q658 q49 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q660 := Oom.fuse_both _ _ _ _ _ _ q659 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q663 := fun (q661 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q49 (Oom.dot (Int.ofNat 1) q80 (Oom.dot
                                                                        (Int.negSucc 0) q81 Oom.dotZ))))) => Oom.Laws.V_sub_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q49 _ _ _
                                                                        (@Oom.Order.step _ _ q81 q80 _ _ rfl) rfl) q661)
                                                                      have q664 := Oom.fuse_left _ _ _ _ _ _ q377 q81 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q665 := Oom.fuse_left _ _ _ _ _ _ q664 q80 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                      have q666 := Oom.fuse_cancel _ _ _ _ _ _ q665 q49 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q667 := Oom.fuse_both _ _ _ _ _ _ q666 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q668 := Oom.fuse_left _ _ _ _ _ _ q368 (Oom.V c.dJ) (Int.ofNat 10) (Int.ofNat 10) rfl
                                                                      have q669 := Oom.fuse_left _ _ _ _ _ _ q668 q81 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q670 := Oom.fuse_cancel _ _ _ _ _ _ q669 q80 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q671 := Oom.fuse_both _ _ _ _ _ _ q670 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q672 := Oom.Laws.V_le _ _ (Oom.eq_le (hi c) _ (@Eq.refl ℕ (20 * c.dp)))
                                                                      have q673 := Oom.fuse_left _ _ _ _ _ _ q376 (Oom.V (20 * c.dp)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q674 := Oom.fuse_cancel _ _ _ _ _ _ q673 q80 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q675 := Oom.fuse_both _ _ _ _ _ _ q674 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q676 := Oom.fuse_cancel _ _ _ _ _ _ q368 (Oom.V (20 * c.dp)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                      have q677 := Oom.fuse_both _ _ _ _ _ _ q676 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q678 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (20 * c.dp)) _ (@Eq.refl ℕ 20)
                                                                      have q679 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (20 * c.dp)) (Oom.dot (Int.ofNat 20) q6 Oom.dotZ))) q678
                                                                      have q680 := Oom.fuse_pos _ _ _ _ _ _ q677 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q679
                                                                      have q681 := Oom.fuse_neg _ _ _ _ _ _ q675 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q680
                                                                      have q682 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q80 (Oom.dot (Int.ofNat 1) (Oom.V
                                                                        (20 * c.dp)) Oom.dotZ)))) _ q672 q681
                                                                      have q683 := Oom.fuse_pos _ _ _ _ _ _ q671 rfl rfl rfl true _ q472 (Oom.FM.Forward.toHolds _ _ q682)
                                                                      have q684 := Oom.fuse_neg _ _ _ _ _ _ q667 rfl rfl rfl false false q683
                                                                      have q685 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q663 q684)
                                                                      have q686 := Oom.fuse_pos _ _ _ _ _ _ q660 rfl rfl rfl true _ q331 q685
                                                                      have q687 := Oom.fuse_neg _ _ _ _ _ _ q655 rfl rfl rfl false false q686
                                                                      have q688 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q48 (Oom.dot (Int.negSucc 0) q49 (Oom.dot
                                                                        (Int.ofNat 1) q50 Oom.dotZ))))) _ (@Oom.Laws.V_sub_lo _ q2 _ rfl) q687
                                                                      have q689 := Oom.fuse_cancel _ _ _ _ _ _ q635 q48 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q690 := Oom.fuse_both _ _ _ _ _ _ q689 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q691 := Oom.fuse_pos _ _ _ _ _ _ q690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q688)
                                                                      have q692 := Oom.fuse_left _ _ _ _ _ _ q643 q48 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q693 := Oom.fuse_cancel _ _ _ _ _ _ q692 q291 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q694 := Oom.fuse_both _ _ _ _ _ _ q693 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q695 := Oom.fuse_neg _ _ _ _ _ _ q694 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q691
                                                                      have q696 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q650 q695)
                                                                      have q697 := Oom.fuse_cancel _ _ _ _ _ _ q635 q291 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q698 := Oom.fuse_both _ _ _ _ _ _ q697 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q699 := Oom.fuse_pos _ _ _ _ _ _ q698 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q696
                                                                      have q700 := Oom.fuse_left _ _ _ _ _ _ q643 q291 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q701 := Oom.fuse_cancel _ _ _ _ _ _ q700 q43 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q702 := Oom.fuse_both _ _ _ _ _ _ q701 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q703 := Oom.fuse_neg _ _ _ _ _ _ q702 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q699
                                                                      have q704 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q43 (Oom.dot (Int.negSucc 0) q291 Oom.dotZ)))) _ q647 q703
                                                                      have q705 := Oom.fuse_cancel _ _ _ _ _ _ q635 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q706 := Oom.fuse_both _ _ _ _ _ _ q705 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q707 := Oom.fuse_pos _ _ _ _ _ _ q706 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q704)
                                                                      have q708 := Oom.fuse_neg _ _ _ _ _ _ q646 rfl rfl rfl false false q707
                                                                      have q709 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q641 q708)
                                                                      have q710 := Oom.fuse_pos _ _ _ _ _ _ q637 rfl rfl rfl true _ Oom.miss_zero q709
                                                                      have q713 := fun (q711 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q21 (Oom.dot (Int.negSucc 0) q313 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                                        (Oom.eq_le _ _ (Oom.eq_bwd _ _ (card_vector q2))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q313 q21 _ _ rfl) q711)
                                                                      have q714 := Oom.fuse_left _ _ _ _ _ _ q64 q50 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q715 := Oom.fuse_cancel _ _ _ _ _ _ q714 q313 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q716 := Oom.fuse_both _ _ _ _ _ _ q715 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q717 := Oom.fuse_neg _ _ _ _ _ _ q716 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q78
                                                                      have q718 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q313 (Oom.dot (Int.negSucc 0) q50 Oom.dotZ)))) _
                                                                        (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ q2 :))) q717
                                                                      have q719 := Oom.fuse_cancel _ _ _ _ _ _ q68 q313 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q720 := Oom.fuse_both _ _ _ _ _ _ q719 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                      have q721 := Oom.fuse_pos _ _ _ _ _ _ q720 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q718)
                                                                      have q722 := Oom.fuse_left _ _ _ _ _ _ q64 q313 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q723 := Oom.fuse_cancel _ _ _ _ _ _ q722 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                      have q724 := Oom.fuse_both _ _ _ _ _ _ q723 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q725 := Oom.fuse_neg _ _ _ _ _ _ q724 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q721
                                                                      have q726 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q713 q725)
                                                                      have q727 := Oom.fuse_pos _ _ _ _ _ _ q633 rfl rfl rfl true _ q710 q726
                                                                      have q728 := Oom.fuse_neg _ _ _ _ _ _ q628 rfl rfl rfl false false q727
                                                                      have q729 := Oom.fuse_right _ _ _ _ _ _ q14 q6 (Int.ofNat 2020) (Int.ofNat 2020) rfl
                                                                      have q730 := Oom.fuse_right _ _ _ _ _ _ q729 (Oom.V c.dJ) (Int.negSucc 9) (Int.negSucc 9) rfl
                                                                      have q731 := Oom.fuse_cancel _ _ _ _ _ _ q730 q22 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q732 := Oom.fuse_both _ _ _ _ _ _ q731 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                      have q733 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999997980)
                                                                        (Int.ofNat 9999999999999997980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                      have q734 := Oom.fuse_cancel _ _ _ _ _ _ q733 q6 (Int.negSucc 9999999999999997979) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q735 := @Eq.refl ℤ (Int.negSucc 9999999999999997980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      have q736 := Oom.fuse_both _ _ _ _ _ _ q734 Oom.dotU (Int.negSucc 0)
                                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q735
                                                                      have q737 := Oom.fuse_pos _ _ _ _ _ _ q736 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q251
                                                                      have q738 := Oom.fuse_both _ _ _ _ _ _ q344 q6 (Int.ofNat 2020) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999997979) rfl
                                                                      have q739 := Oom.fuse_cancel _ _ _ _ _ _ q738 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 1) rfl
                                                                      have q740 := Oom.fuse_both _ _ _ _ _ _ q739 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                      have q741 := Oom.fuse_pos _ _ _ _ _ _ q740 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q737 q270
                                                                      have q742 := Oom.fuse_pos _ _ _ _ _ _ q732 rfl rfl rfl false _ q741 q709
                                                                      let q743 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q20 q515)
                                                                      have q744 := Oom.FM.Forward.constImp (Oom.Miss false q743) _ q742
                                                                      have q745 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000)
                                                                        (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                      have q746 := Oom.fuse_cancel _ _ _ _ _ _ q745 q6 (Int.negSucc 1999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q747 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                      have q748 := Oom.fuse_both _ _ _ _ _ _ q746 Oom.dotU (Int.negSucc 0)
                                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q747
                                                                      have q749 := Oom.fuse_pos _ _ _ _ _ _ q748 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q251
                                                                      have q750 := Oom.fuse_right _ _ _ _ _ _ q14 q6 (Int.negSucc 1999) (Int.negSucc 1999) rfl
                                                                      have q751 := Oom.fuse_cancel _ _ _ _ _ _ q750 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q752 := Oom.fuse_both _ _ _ _ _ _ q751 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                      have q753 := Oom.fuse_pos _ _ _ _ _ _ q752 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q749 q726
                                                                      have q754 := Oom.FM.Forward.constImp (Oom.Miss false q743) _ q753
                                                                      have q755 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q624 q728 q744 q754)
                                                                      have q756 := Oom.fuse_cancel _ _ _ _ _ _ q369 q20 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q757 := Oom.fuse_both _ _ _ _ _ _ q756 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q758 := Oom.fuse_pos _ _ _ _ _ _ q757 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q755
                                                                      have q759 := Oom.fuse_left _ _ _ _ _ _ q377 q20 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q760 := Oom.fuse_cancel _ _ _ _ _ _ q759 q9 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q761 := Oom.fuse_both _ _ _ _ _ _ q760 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q762 := Oom.fuse_neg _ _ _ _ _ _ q761 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q758
                                                                      have q763 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q618 q762)
                                                                      have q764 := Oom.fuse_cancel _ _ _ _ _ _ q369 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                      have q765 := Oom.fuse_both _ _ _ _ _ _ q764 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q766 := Oom.fuse_pos _ _ _ _ _ _ q765 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q763
                                                                      have q767 := Oom.fuse_left _ _ _ _ _ _ q377 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q768 := Oom.fuse_cancel _ _ _ _ _ _ q767 q11 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q769 := Oom.fuse_both _ _ _ _ _ _ q768 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q770 := Oom.fuse_neg _ _ _ _ _ _ q769 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q766
                                                                      have q771 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q615 q770)
                                                                      have q772 := Oom.fuse_pos _ _ _ _ _ _ q371 rfl rfl rfl true _ Oom.miss_zero q771
                                                                      have q773 := Oom.fuse_left _ _ _ _ _ _ q377 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                      have q774 := Oom.fuse_cancel _ _ _ _ _ _ q773 q373 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q775 := Oom.fuse_both _ _ _ _ _ _ q774 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                      have q776 := Oom.fuse_neg _ _ _ _ _ _ q775 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q772
                                                                      have q780 := fun (q550 : Nat.lt q4 (Fintype.card (Fin c.q))) => have q612 := (fun (q610 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q373
                                                                        (Oom.dot (Int.negSucc 0) q11 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q550) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q11 q373 _ _ rfl) q610) :);
                                                                        have q777 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q612 q776) :); have q778 := (Oom.fuse_pos _ _ _ _ _ _ q543 rfl rfl rfl false _ Oom.miss_zero q777 :);
                                                                        (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q373 (Oom.dot (Int.ofNat 1) q382 Oom.dotZ)))) _
                                                                           (Oom.Laws.L_leRow _ _ q551) q609 q778 :)
                                                                      exact Nat.le_antisymm (Nat.le_of_not_gt q549) (Nat.le_of_not_gt q780)))

/-- Choice of lane decoding we will give for `Feedback`. -/
def unlane : c.Unlane :=
  (split c).toEquiv.trans ((Equiv.prodAssoc ..).trans ((slice c).prodCongr (grid c)))

/-- Basic letter encoding. -/
def basic : (Block c → Bool) ≃ Fin (2 ^ L c) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin]; simp [Block, L])

/-- Zero-preserving letter encoding. -/
def blockEquiv : (Block c → Bool) ≃ Fin (2 ^ L c) :=
  (basic c).trans (Equiv.swap ((basic c) (fun _ => false)) ⟨0, by positivity⟩)

lemma zero : ((blockEquiv c) (fun _ => false)).val = 0 := by simp [blockEquiv]

/-- Decode a letter. -/
def bit (x : ℕ) : Block c → Bool :=
  if h : x < 2 ^ L c then (blockEquiv c).symm ⟨x, h⟩ else fun _ => false

lemma bit_ok {x} (hx : x < 2 ^ L c) : (blockEquiv c (bit c x)).val = x := by simp [bit, hx]

lemma bit_put (v) : bit c (blockEquiv c v).val = v := by simp [bit]

lemma bit_zero : bit c 0 = fun _ => false := (zero c ▸ bit_put c _)

end Seed

/-- Exterior letter (given chunk and low index). -/
def air {c : Scale} (x : c.Exterior) (a : c.Outer) (s : Stripe c) : ℕ :=
  (Seed.blockEquiv c (fun b => x a (Seed.grid c (s, b)))).val

namespace Seed

variable {c : Scale} (g : c.Prepared)

open scoped Classical
open Scale (Dir)

/-- Initial line assignment via prepared chunk assignment. -/
def lines : Lines c.Outer (Fin g.n) Unit (hi c) (lo c) :=
  fun v h _ => Function.extend g.pin (fun a => some (a, 0)) (fun _ => none) (v, slice c h)

lemma thin : (lines g).Thin := by
  have identify {z a t} (e : (lines g).spot z = some (a, t)) :
      z = (((g.pin a).1, (slice c).symm (g.pin a).2, t), ()) := by
    rcases z with ⟨⟨v, h, s⟩, _⟩
    dsimp only [Lines.spot, lines, Function.extend] at e
    split at e
    next h' =>
      simp only [Option.map_some, zero_add, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp [h'.choose_spec]
    next => contradiction
  rintro z z' ⟨a, t⟩ e e'
  exact (identify e).trans (identify e').symm

/-- Reading letter bit gives corresponding prepared input bit. -/
lemma input (x) (z : Fin g.n × First c) (b) :
    bit c ((lines g).ext (air x) z ()) b =
      g.input (unlane c) x z.1 ((split c).symm (z.2, b)) := by
  simp only [Lines.ext, Lines.spot, lines, Scale.Prepared.input, unlane,
    Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv,
    AddEquiv.apply_symm_apply, Equiv.prodCongr_apply, Equiv.prodAssoc_apply, Prod.map]
  unfold Function.extend
  split
  · simp [air, bit_put]
  · exact congrFun (bit_zero c) b

end OAI.NumberTheory.HeckeWeil.Flats.Press.Seed
