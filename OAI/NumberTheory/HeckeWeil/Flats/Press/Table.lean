-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Tape

/-! Private metadata records: table indexing and scratch placement. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

variable (c : Scale)

/-- Bits per word. -/
def word := c.p ^ ⌜128⌝

/-- Word of private metadata. -/
abbrev Word := Bits (word c)

/-- Depth band for a file (chunk count per page). -/
def strip := c.T ^ 2 / c.p ^ 13

/-- One metadata word per lane packed into a chunk. -/
structure Offset (Y : Type) where
  bit : (Y × Fin (word c)) ↪ Fin c.q

/-- One chunk location per base within a depth band. -/
structure Placement (B : Type) where
  loc : B ↪ c.Inner
  start : ℕ
  assign b : depth (loc b) ∈ Ico start (start + strip c)

variable {c : Scale} {B Y : Type}

/-- Allocate lane words given room. -/
def offset [Finite Y] (small : Nat.card Y ≤ c.q / word c) : Offset c Y := by
  letI := Fintype.ofFinite Y
  exact ⟨(Function.Embedding.nonempty_of_card_le (by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 := Fintype.card (Fin c.q)
                                                      let q3 := word c
                                                      have q4 := @Oom.fcard (Y × Fin q3) (instFintypeProd Y (Fin q3))
                                                      have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                      let q6 := Oom.V c.dp
                                                      have q7 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 19) (Int.ofNat 20) rfl
                                                      have q8 := Oom.fuse_right _ _ _ _ _ _ q7 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      let q9 := Oom.L (Nat.card (Y × Fin q3))
                                                      have q10 := Oom.fuse_left _ _ _ _ _ _ q8 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      let q11 := Oom.L (Fintype.card (Y × Fin q3))
                                                      have q12 := Oom.fuse_cancel _ _ _ _ _ _ q10 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q14 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                      have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q6 (Int.ofNat 20) (Int.negSucc 19) rfl
                                                      have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q19 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_prod Y (Fin q3)))
                                                      let q21 := Nat.card (Fin q3)
                                                      let q22 := Oom.L (Nat.card Y * q21)
                                                      have q24 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card Y * q21))
                                                      have q26 := fun (q20 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q22 (Oom.dot (Int.ofNat 1) (Oom.L q21) (Oom.dot (Int.ofNat 1) (Oom.L
                                                        (Nat.card Y)) Oom.dotZ))))) (q23 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q22 Oom.dotZ))) => And.left q24 (@Oom.Order.restore _ _ _ _
                                                        (@Oom.Order.ins _ q22 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q20) q23
                                                      have q27 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L (Nat.card Y)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q28 := Oom.fuse_left _ _ _ _ _ _ q27 (Oom.L q21) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q22 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q31 := Oom.fuse_both _ _ _ _ _ _ q14 q6 (Int.ofNat 20) (Int.ofNat 128) (Int.ofNat 148) rfl
                                                      have q32 := Oom.fuse_left _ _ _ _ _ _ q31 (Oom.V c.dJ) (Int.negSucc 9) (Int.negSucc 9) rfl
                                                      have q33 := Oom.fuse_left _ _ _ _ _ _ q32 (Oom.L (Nat.card Y)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 (Oom.L q21) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q36 := Oom.fuse_cancel _ _ _ _ _ _ q14 q6 (Int.ofNat 148) (Int.negSucc 147) rfl
                                                      have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 (Oom.L (Nat.card Y)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q40 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 147) (Int.ofNat 148) rfl
                                                      have q41 := Oom.fuse_right _ _ _ _ _ _ q40 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      let q42 := Oom.L (c.q / q3)
                                                      have q43 := Oom.fuse_left _ _ _ _ _ _ q41 q42 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q44 := Oom.fuse_cancel _ _ _ _ _ _ q43 (Oom.L (Nat.card Y)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      let q47 := Oom.L q3
                                                      have q50 := fun (q46 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q42 (Oom.dot (Int.negSucc 0) q47 (Oom.dot (Int.ofNat 1) (Oom.L c.q) Oom.dotZ)))))
                                                        (q48 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q42 Oom.dotZ))) => And.left (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.q / q3)))
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q42 _ _ _ (@Oom.Order.step _ _ _ q47 _ _ rfl) rfl) q46) q48
                                                      have q51 := Oom.fuse_left _ _ _ _ _ _ q41 (Oom.L c.q) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q52 := Oom.fuse_left _ _ _ _ _ _ q51 q47 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 q42 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q55 := Oom.fuse_both _ _ _ _ _ _ q14 q6 (Int.ofNat 148) (Int.negSucc 127) (Int.ofNat 20) rfl
                                                      have q56 := Oom.fuse_left _ _ _ _ _ _ q55 (Oom.V c.dJ) (Int.negSucc 9) (Int.negSucc 9) rfl
                                                      have q57 := Oom.fuse_left _ _ _ _ _ _ q56 (Oom.L c.q) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 q47 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q60 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.q_eq c))
                                                      let q62 := Oom.L (c.H / c.p ^ 20)
                                                      let q63 := Oom.L (c.p ^ 20)
                                                      let q65 := Oom.dot (Int.negSucc 0) q62 Oom.dotZ
                                                      have q66 := Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.H / c.p ^ 20 :))
                                                      have q68 := fun (q61 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q62 (Oom.dot (Int.negSucc 0) q63 (Oom.dot (Int.ofNat 1) (Oom.L c.H) Oom.dotZ)))))
                                                        (q64 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q65)) => And.left q66 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q62 _ _ _ (@Oom.Order.step _ _ _ q63 _ _ rfl) rfl) q61) q64
                                                      have q69 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q70 := Oom.fuse_left _ _ _ _ _ _ q69 q63 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q71 := Oom.fuse_cancel _ _ _ _ _ _ q70 q62 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q73 := Oom.fuse_left _ _ _ _ _ _ q15 (Oom.V c.dJ) (Int.negSucc 9) (Int.negSucc 9) rfl
                                                      have q74 := Oom.fuse_left _ _ _ _ _ _ q73 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 q63 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q77 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.H_eq c))
                                                      have q78 := Oom.fuse_right _ _ _ _ _ _ q5 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      let q79 := Oom.L (2 ^ c.dH)
                                                      have q80 := Oom.fuse_left _ _ _ _ _ _ q78 q79 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q83 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dH :))
                                                      have q84 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
                                                      have q85 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q88 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                      have q89 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) (Oom.dot (Int.ofNat 10) (Oom.V c.dJ) Oom.dotZ))) q88
                                                      have q90 := Oom.fuse_pos _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q89
                                                      have q91 := Oom.fuse_left _ _ _ _ _ _ q78 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q94 := Oom.fuse_neg _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q90
                                                      have q95 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V c.dH) (Oom.dot (Int.ofNat 1) (Oom.V (10 * c.dJ)) Oom.dotZ)))) _ q84 q94
                                                      have q96 := Oom.fuse_cancel _ _ _ _ _ _ q85 (Oom.V c.dH) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q98 := Oom.fuse_pos _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q95)
                                                      have q99 := Oom.fuse_left _ _ _ _ _ _ q78 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 q79 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q102 := Oom.fuse_neg _ _ _ _ _ _ q101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q98
                                                      have q103 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q79 (Oom.dot (Int.ofNat 1) (Oom.V c.dH) Oom.dotZ)))) _ q83 q102
                                                      have q104 := Oom.fuse_cancel _ _ _ _ _ _ q85 q79 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q106 := Oom.fuse_pos _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q103)
                                                      have q107 := Oom.fuse_neg _ _ _ _ _ _ q82 rfl rfl rfl false false q106
                                                      have q108 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.H) (Oom.dot (Int.ofNat 1) q79 Oom.dotZ)))) _ q77 q107
                                                      have q109 := Oom.fuse_cancel _ _ _ _ _ _ q85 (Oom.L c.H) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q111 := Oom.fuse_pos _ _ _ _ _ _ q110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q108)
                                                      have q112 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ 20 :)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                                      have q113 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20)
                                                      have q114 := Oom.fuse_right _ _ _ _ _ _ q113 q6 (Int.negSucc 19) (Int.ofNat 1) rfl
                                                      let q115 := Oom.L c.p
                                                      have q116 := Oom.fuse_left _ _ _ _ _ _ q114 q115 (Int.negSucc 19) (Int.negSucc 0) rfl
                                                      have q117 := Oom.fuse_cancel _ _ _ _ _ _ q116 q63 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q121 := fun (q119 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q115 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                                        (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q115 _ _ rfl) q119)
                                                      have q122 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q123 := Oom.fuse_left _ _ _ _ _ _ q122 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 q115 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q126 := Oom.fuse_cancel _ _ _ _ _ _ q14 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q129 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                                      have q130 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q6 Oom.dotZ)) :) q129
                                                      have q131 := Oom.fuse_pos _ _ _ _ _ _ q128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q130
                                                      have q132 := Oom.fuse_neg _ _ _ _ _ _ q125 rfl rfl rfl false false q131
                                                      have q133 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q121 q132)
                                                      have q134 := Oom.fuse_cancel _ _ _ _ _ _ q126 q115 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q136 := Oom.fuse_pos _ _ _ _ _ _ q135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q133
                                                      have q137 := Oom.fuse_neg _ _ _ _ _ _ q118 rfl rfl rfl false false q136
                                                      have q138 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q63 (Oom.dot (Int.negSucc 19) q115 Oom.dotZ)))) _ q112 q137
                                                      have q139 := Oom.fuse_pos _ _ _ _ _ _ q76 rfl rfl rfl true _ q111 (Oom.FM.Forward.toHolds _ _ q138)
                                                      have q140 := Oom.fuse_neg _ _ _ _ _ _ q72 rfl rfl rfl false false q139
                                                      have q141 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
                                                      have q142 := Oom.fuse_both _ _ _ _ _ _ q141 q6 (Int.ofNat 20) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999979) rfl
                                                      have q143 := Oom.fuse_cancel _ _ _ _ _ _ q142 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 1) rfl
                                                      have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      let q146 := Oom.V (shield 1000000000000000000 * c.S)
                                                      have q148 := fun (q145 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q146 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q146 q6 _ _ rfl) q145)
                                                      have q149 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                      have q150 := Oom.fuse_left _ _ _ _ _ _ q149 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q151 := Oom.fuse_cancel _ _ _ _ _ _ q150 q146 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q152 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q153 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 0)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q152
                                                      let q155 := Oom.V (shield 1000000000000000000 * c.dS)
                                                      have q157 := fun (q154 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q155 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                        (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q155 _ _ _ rfl) q154)
                                                      let q159 := Oom.V (shield 1000000000000000000 * c.R)
                                                      have q161 := fun (q158 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q159 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                        (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q159 _ _ _ rfl) q158)
                                                      let q163 := Oom.V (shield 1000000000000000000 * c.R0)
                                                      have q165 := fun (q162 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q163 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                        (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q163 _ _ _ rfl) q162)
                                                      have q166 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      let q169 := Oom.V (shield 1000000000000000000 * c.M)
                                                      have q171 := fun (q168 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q169 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                        (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q169 _ _ _ rfl) q168)
                                                      have q172 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                      have q176 := fun (q174 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                        Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q174)
                                                      have q177 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                      have q178 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q177)
                                                      have q179 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q180 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                      have q181 := Oom.fuse_pos _ _ _ _ _ _ q180 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q178
                                                      have q182 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q183 := Oom.fuse_cancel _ _ _ _ _ _ q182 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q184 := Oom.fuse_both _ _ _ _ _ _ q183 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                      have q185 := Oom.fuse_neg _ _ _ _ _ _ q184 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q181
                                                      have q186 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q176 q185)
                                                      have q187 := Oom.fuse_pos _ _ _ _ _ _ q173 rfl rfl rfl true _ Oom.miss_zero q186
                                                      have q188 := Oom.fuse_left _ _ _ _ _ _ q149 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q189 := Oom.fuse_cancel _ _ _ _ _ _ q188 q169 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q190 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                      have q191 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q190
                                                      have q192 := Oom.fuse_neg _ _ _ _ _ _ q191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q187
                                                      have q193 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q169 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q192
                                                      have q194 := Oom.fuse_cancel _ _ _ _ _ _ q14 q169 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q196 := Oom.fuse_pos _ _ _ _ _ _ q195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q193)
                                                      have q197 := Oom.fuse_left _ _ _ _ _ _ q5 q169 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q190
                                                      have q200 := Oom.fuse_neg _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q196
                                                      have q201 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q171 q200)
                                                      have q202 := Oom.fuse_pos _ _ _ _ _ _ q167 rfl rfl rfl true _ Oom.miss_zero q201
                                                      have q203 := Oom.fuse_left _ _ _ _ _ _ q149 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q204 := Oom.fuse_cancel _ _ _ _ _ _ q203 q163 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q205 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                      have q206 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000) q205
                                                      have q207 := Oom.fuse_neg _ _ _ _ _ _ q206 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q202
                                                      have q208 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q163 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q207
                                                      have q209 := Oom.fuse_cancel _ _ _ _ _ _ q14 q163 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q210 := Oom.fuse_both _ _ _ _ _ _ q209 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q211 := Oom.fuse_pos _ _ _ _ _ _ q210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q208)
                                                      have q212 := Oom.fuse_left _ _ _ _ _ _ q5 q163 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q213 := Oom.fuse_cancel _ _ _ _ _ _ q212 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q214 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q205
                                                      have q215 := Oom.fuse_neg _ _ _ _ _ _ q214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q211
                                                      have q216 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q165 q215)
                                                      have q217 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q219 := Oom.fuse_pos _ _ _ _ _ _ q218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q216
                                                      have q220 := Oom.fuse_left _ _ _ _ _ _ q149 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q221 := Oom.fuse_cancel _ _ _ _ _ _ q220 q159 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q222 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q223 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q222
                                                      have q224 := Oom.fuse_neg _ _ _ _ _ _ q223 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q219
                                                      have q225 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q159 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q224
                                                      have q226 := Oom.fuse_cancel _ _ _ _ _ _ q14 q159 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q228 := Oom.fuse_pos _ _ _ _ _ _ q227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q225)
                                                      have q229 := Oom.fuse_left _ _ _ _ _ _ q5 q159 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q222
                                                      have q232 := Oom.fuse_neg _ _ _ _ _ _ q231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q228
                                                      have q233 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q161 q232)
                                                      have q234 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q236 := Oom.fuse_pos _ _ _ _ _ _ q235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q233
                                                      have q237 := Oom.fuse_left _ _ _ _ _ _ q149 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q238 := Oom.fuse_cancel _ _ _ _ _ _ q237 q155 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q239 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q240 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q239
                                                      have q241 := Oom.fuse_neg _ _ _ _ _ _ q240 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q236
                                                      have q242 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q155 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q241
                                                      have q243 := Oom.fuse_cancel _ _ _ _ _ _ q14 q155 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q244 := Oom.fuse_both _ _ _ _ _ _ q243 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q245 := Oom.fuse_pos _ _ _ _ _ _ q244 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q242)
                                                      have q246 := Oom.fuse_left _ _ _ _ _ _ q5 q155 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q239
                                                      have q249 := Oom.fuse_neg _ _ _ _ _ _ q248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q245
                                                      have q250 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q157 q249)
                                                      have q251 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q253 := Oom.fuse_pos _ _ _ _ _ _ q252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q250
                                                      have q254 := Oom.fuse_neg _ _ _ _ _ _ q153 rfl rfl rfl false false q253
                                                      have q255 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q146 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q254
                                                      have q256 := Oom.fuse_cancel _ _ _ _ _ _ q14 q146 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q258 := Oom.fuse_pos _ _ _ _ _ _ q257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q255)
                                                      have q259 := Oom.fuse_left _ _ _ _ _ _ q5 q146 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q260 := Oom.fuse_cancel _ _ _ _ _ _ q259 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q261 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.ofNat 0)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q152
                                                      have q262 := Oom.fuse_neg _ _ _ _ _ _ q261 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q258
                                                      have q263 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q148 q262)
                                                      have q264 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980)
                                                        (Int.ofNat 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 q6 (Int.negSucc 9999999999999999979) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q266 := @Eq.refl ℤ (Int.negSucc 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q267 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.negSucc 0)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q266
                                                      have q268 := Oom.fuse_pos _ _ _ _ _ _ q267 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q263
                                                      have q271 := fun (q269 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V
                                                        (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q269)
                                                      have q272 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                      have q273 := Oom.fuse_left _ _ _ _ _ _ q272 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q274 := Oom.fuse_cancel _ _ _ _ _ _ q273 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q275 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q276 := Oom.fuse_cancel _ _ _ _ _ _ q14 q6 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                      have q277 := Oom.fuse_cancel _ _ _ _ _ _ q276 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q278 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q279 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot
                                                        (Int.negSucc 999999999999999999) q6 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                      have q280 := Oom.fuse_pos _ _ _ _ _ _ q278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q279
                                                      have q281 := Oom.fuse_neg _ _ _ _ _ _ q275 rfl rfl rfl false false q280
                                                      have q282 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q271 q281)
                                                      have q283 := Oom.fuse_pos _ _ _ _ _ _ q144 rfl rfl rfl true _ q268 q282
                                                      have q284 := Oom.fuse_cancel _ _ _ _ _ _ q8 q62 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q285 := Oom.fuse_both _ _ _ _ _ _ q284 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q286 := Oom.fuse_neg _ _ _ _ _ _ q285 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q283
                                                      have q287 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q68 q140 q286)
                                                      have q288 := Oom.fuse_cancel _ _ _ _ _ _ q16 q62 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q290 := Oom.fuse_pos _ _ _ _ _ _ q289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q287
                                                      have q291 := Oom.fuse_left _ _ _ _ _ _ q8 q62 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q292 := Oom.fuse_cancel _ _ _ _ _ _ q291 (Oom.L c.q) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q293 := Oom.fuse_both _ _ _ _ _ _ q292 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q294 := Oom.fuse_neg _ _ _ _ _ _ q293 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q290
                                                      have q295 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.q) (Oom.dot (Int.ofNat 1) q62 Oom.dotZ)))) _ q60 q294
                                                      have q296 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L c.q) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q298 := Oom.fuse_pos _ _ _ _ _ _ q297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q295)
                                                      let q300 := Oom.L (c.p ^ shield 128)
                                                      let q301 := Oom.dot (Int.negSucc 0) q300 Oom.dotZ
                                                      have q303 := fun (q299 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q47 q301))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ q3 (@Eq.refl ℕ (c.p ^ shield 128 :)))
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q300 q47 _ q301 rfl) q299)
                                                      have q304 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 127) (Int.ofNat 128) rfl
                                                      have q305 := Oom.fuse_left _ _ _ _ _ _ q304 q300 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q307 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q308 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 128 :)) _ (shield_eq 128) (@Eq.refl Bool true)
                                                      have q309 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 128)
                                                      have q310 := Oom.fuse_right _ _ _ _ _ _ q309 q6 (Int.negSucc 127) (Int.ofNat 1) rfl
                                                      have q311 := Oom.fuse_left _ _ _ _ _ _ q310 q115 (Int.negSucc 127) (Int.negSucc 0) rfl
                                                      have q312 := Oom.fuse_cancel _ _ _ _ _ _ q311 q300 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q314 := Oom.fuse_neg _ _ _ _ _ _ q313 rfl rfl rfl false false q136
                                                      have q315 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q300 (Oom.dot (Int.negSucc 127) q115 Oom.dotZ)))) _ q308 q314
                                                      have q316 := Oom.fuse_cancel _ _ _ _ _ _ q14 q6 (Int.ofNat 128) (Int.negSucc 127) rfl
                                                      have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 q300 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q319 := Oom.fuse_pos _ _ _ _ _ _ q318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q315)
                                                      have q320 := Oom.fuse_neg _ _ _ _ _ _ q307 rfl rfl rfl false false q319
                                                      have q321 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q303 q320)
                                                      have q322 := Oom.fuse_pos _ _ _ _ _ _ q59 rfl rfl rfl true _ q298 q321
                                                      have q323 := Oom.fuse_neg _ _ _ _ _ _ q54 rfl rfl rfl false false q322
                                                      have q324 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999852)
                                                        (Int.ofNat 9999999999999999852000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q325 := Oom.fuse_cancel _ _ _ _ _ _ q324 q6 (Int.negSucc 9999999999999999851) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q326 := @Eq.refl ℤ (Int.negSucc 9999999999999999852000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q327 := Oom.fuse_both _ _ _ _ _ _ q325 Oom.dotU (Int.negSucc 0)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q326
                                                      have q328 := Oom.fuse_pos _ _ _ _ _ _ q327 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q263
                                                      have q329 := Oom.fuse_both _ _ _ _ _ _ q141 q6 (Int.ofNat 148) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999851) rfl
                                                      have q330 := Oom.fuse_cancel _ _ _ _ _ _ q329 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 1) rfl
                                                      have q331 := Oom.fuse_both _ _ _ _ _ _ q330 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q332 := Oom.fuse_pos _ _ _ _ _ _ q331 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q328 q282
                                                      have q333 := Oom.fuse_cancel _ _ _ _ _ _ q41 q42 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q334 := Oom.fuse_both _ _ _ _ _ _ q333 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q335 := Oom.fuse_neg _ _ _ _ _ _ q334 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q332
                                                      have q336 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q50 q323 q335)
                                                      have q337 := Oom.fuse_cancel _ _ _ _ _ _ q37 q42 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q339 := Oom.fuse_pos _ _ _ _ _ _ q338 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q336
                                                      have q340 := Oom.fuse_neg _ _ _ _ _ _ q45 rfl rfl rfl false false q339
                                                      have q341 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Y)) (Oom.dot (Int.ofNat 1) q42 Oom.dotZ)))) _
                                                        (Oom.Laws.L_leRow _ _ small) q340
                                                      have q342 := Oom.fuse_pos _ _ _ _ _ _ q39 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q341)
                                                      have q343 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q3))
                                                      have q344 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 128) (Int.negSucc 127) rfl
                                                      have q345 := Oom.fuse_left _ _ _ _ _ _ q344 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q346 := Oom.fuse_cancel _ _ _ _ _ _ q345 (Oom.L q21) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q347 := Oom.fuse_both _ _ _ _ _ _ q346 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q348 := Oom.Laws.L_leRow _ _ (Oom.eq_le q3 _ (@Eq.refl ℕ (c.p ^ shield 128 :)))
                                                      have q349 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 128 :)) _ (shield_eq 128) (@Eq.refl Bool true)
                                                      have q350 := Oom.fuse_right _ _ _ _ _ _ q309 q6 (Int.ofNat 128) (Int.negSucc 0) rfl
                                                      have q351 := Oom.fuse_left _ _ _ _ _ _ q350 q115 (Int.ofNat 128) (Int.ofNat 1) rfl
                                                      have q352 := Oom.fuse_cancel _ _ _ _ _ _ q351 q300 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q353 := Oom.fuse_both _ _ _ _ _ _ q352 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q354 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                                      have q355 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q356 := Oom.fuse_left _ _ _ _ _ _ q355 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 q115 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q358 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q359 := Oom.fuse_cancel _ _ _ _ _ _ q14 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q360 := Oom.fuse_cancel _ _ _ _ _ _ q359 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q361 := Oom.fuse_both _ _ _ _ _ _ q360 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q362 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                                      have q363 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q6 Oom.dotZ)) :) q362
                                                      have q364 := Oom.fuse_pos _ _ _ _ _ _ q361 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q363
                                                      have q365 := Oom.fuse_neg _ _ _ _ _ _ q358 rfl rfl rfl false false q364
                                                      have q366 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q115 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _ q354 q365
                                                      have q367 := Oom.fuse_cancel _ _ _ _ _ _ q359 q115 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q368 := Oom.fuse_both _ _ _ _ _ _ q367 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q369 := Oom.fuse_pos _ _ _ _ _ _ q368 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q366)
                                                      have q370 := Oom.fuse_neg _ _ _ _ _ _ q353 rfl rfl rfl false false q369
                                                      have q371 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128) (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q372 := Oom.fuse_cancel _ _ _ _ _ _ q371 q6 (Int.negSucc 127) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q373 := @Eq.refl ℤ (Int.negSucc 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q374 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.negSucc 0)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q373
                                                      have q375 := Oom.fuse_pos _ _ _ _ _ _ q374 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q263
                                                      have q376 := Oom.fuse_cancel _ _ _ _ _ _ q344 q300 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q377 := Oom.fuse_both _ _ _ _ _ _ q376 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q378 := Oom.fuse_neg _ _ _ _ _ _ q377 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q375
                                                      have q379 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q300 (Oom.dot (Int.ofNat 128) q115 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                        (Int.negSucc 0) Oom.dotU q301)) _ q349 q370 q378
                                                      have q380 := Oom.fuse_cancel _ _ _ _ _ _ q14 q6 (Int.negSucc 127) (Int.ofNat 128) rfl
                                                      have q381 := Oom.fuse_cancel _ _ _ _ _ _ q380 q300 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q383 := Oom.fuse_pos _ _ _ _ _ _ q382 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q379)
                                                      have q384 := Oom.fuse_left _ _ _ _ _ _ q344 q300 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q385 := Oom.fuse_cancel _ _ _ _ _ _ q384 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q386 := Oom.fuse_both _ _ _ _ _ _ q385 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q387 := Oom.fuse_neg _ _ _ _ _ _ q386 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q383
                                                      have q388 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q47 (Oom.dot (Int.ofNat 1) q300 Oom.dotZ)))) _ q348 q387
                                                      have q389 := Oom.fuse_cancel _ _ _ _ _ _ q380 q47 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q390 := Oom.fuse_both _ _ _ _ _ _ q389 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q391 := Oom.fuse_pos _ _ _ _ _ _ q390 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q388)
                                                      have q392 := Oom.fuse_neg _ _ _ _ _ _ q347 rfl rfl rfl false false q391
                                                      have q393 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q21) (Oom.dot (Int.ofNat 1) q47 Oom.dotZ)))) _ q343 q392
                                                      have q394 := Oom.fuse_pos _ _ _ _ _ _ q35 rfl rfl rfl true _ q342 (Oom.FM.Forward.toHolds _ _ q393)
                                                      have q395 := Oom.fuse_neg _ _ _ _ _ _ q30 rfl rfl rfl false false q394
                                                      have q396 := Oom.FM.Forward.lift2 _ _ _ q26 q395 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q8 q22 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                                                        (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q283)
                                                      have q397 := Oom.fuse_cancel _ _ _ _ _ _ q16 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q398 := Oom.fuse_both _ _ _ _ _ _ q397 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q399 := Oom.fuse_pos _ _ _ _ _ _ q398 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q396)
                                                      have q400 := Oom.fuse_left _ _ _ _ _ _ q8 q22 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q401 := Oom.fuse_cancel _ _ _ _ _ _ q400 q9 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q402 := Oom.fuse_both _ _ _ _ _ _ q401 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q403 := Oom.fuse_neg _ _ _ _ _ _ q402 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q399
                                                      have q404 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q9 (Oom.dot (Int.ofNat 1) q22 Oom.dotZ)))) _ q19 q403
                                                      have q405 := Oom.fuse_pos _ _ _ _ _ _ q18 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q404)
                                                      have q406 := Oom.fuse_neg _ _ _ _ _ _ q13 rfl rfl rfl false false q405
                                                      have q407 := Oom.fuse_cancel _ _ _ _ _ _ q14 q6 (Int.negSucc 19) (Int.ofNat 20) rfl
                                                      have q408 := Oom.fuse_cancel _ _ _ _ _ _ q407 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      have q409 := Oom.fuse_cancel _ _ _ _ _ _ q408 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q410 := Oom.fuse_both _ _ _ _ _ _ q409 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q414 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 20) (Int.negSucc 19) rfl
                                                      have q415 := Oom.fuse_right _ _ _ _ _ _ q414 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q416 := Oom.fuse_left _ _ _ _ _ _ q415 (Oom.L q2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q417 := Oom.fuse_cancel _ _ _ _ _ _ q416 q11 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q420 := Oom.eq_bwd _ _ (@Oom.fcard (Fin c.q) (Fin.fintype c.q))
                                                      have q422 := fun (q419 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin c.q))) Oom.dotZ)))) =>
                                                        Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q420) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q419)
                                                      have q424 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (Nat.card_fin c.q))
                                                      have q426 := fun (q423 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Fin c.q))) (Oom.dot (Int.negSucc 0) (Oom.L c.q) Oom.dotZ)))) =>
                                                        Oom.Laws.L_leRow _ _ q424 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q423)
                                                      have q429 := fun (q427 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.q) q65))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.q_eq c)))
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q62 _ _ q65 rfl) q427)
                                                      let q432 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q63 Oom.dotZ)
                                                      have q433 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                                      have q434 := Oom.binary_eq _ _ (Scale.H_eq c) (Binary.pow c.dH q433)
                                                      have q435 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q433)
                                                      have q437 := fun (q430 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q62 (Oom.dot (Int.ofNat 1) q63 (Oom.dot (Int.negSucc 0) (Oom.L c.H) Oom.dotZ)))))
                                                        (q431 : Oom.Miss false q432) => Oom.Laws.L_div_exact _ _ _ rfl q434 (Binary.pow 20 q435) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q62 _ _ _
                                                        (@Oom.Order.step _ _ _ q63 _ _ rfl) rfl) q430) q431
                                                      have q438 := Oom.fuse_left _ _ _ _ _ _ q415 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q439 := Oom.fuse_left _ _ _ _ _ _ q438 q63 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      have q440 := Oom.fuse_cancel _ _ _ _ _ _ q439 q62 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q441 := Oom.fuse_both _ _ _ _ _ _ q440 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q442 := Oom.fuse_left _ _ _ _ _ _ q407 (Oom.V c.dJ) (Int.ofNat 10) (Int.ofNat 10) rfl
                                                      have q443 := Oom.fuse_left _ _ _ _ _ _ q442 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q444 := Oom.fuse_cancel _ _ _ _ _ _ q443 q63 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q445 := Oom.fuse_both _ _ _ _ _ _ q444 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q448 := fun (q446 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) q79 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                        (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q79 _ _ _ rfl) q446)
                                                      have q449 := Oom.fuse_right _ _ _ _ _ _ q5 (Oom.V c.dJ) (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q450 := Oom.fuse_left _ _ _ _ _ _ q449 q79 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q451 := Oom.fuse_cancel _ _ _ _ _ _ q450 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q452 := Oom.fuse_both _ _ _ _ _ _ q451 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q453 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH :))
                                                      have q456 := fun (q454 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dH) (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                        (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q454)
                                                      have q457 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.V c.dJ) (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      have q458 := Oom.fuse_cancel _ _ _ _ _ _ q457 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q459 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q460 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                      have q461 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (10 * c.dJ)) (Oom.dot (Int.negSucc 9) (Oom.V c.dJ) Oom.dotZ))) q460
                                                      have q462 := Oom.fuse_pos _ _ _ _ _ _ q459 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q461
                                                      have q463 := Oom.fuse_left _ _ _ _ _ _ q449 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q464 := Oom.fuse_cancel _ _ _ _ _ _ q463 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q465 := Oom.fuse_both _ _ _ _ _ _ q464 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q466 := Oom.fuse_neg _ _ _ _ _ _ q465 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q462
                                                      have q467 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q456 q466)
                                                      have q468 := Oom.fuse_cancel _ _ _ _ _ _ q457 (Oom.V c.dH) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q469 := Oom.fuse_both _ _ _ _ _ _ q468 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q470 := Oom.fuse_pos _ _ _ _ _ _ q469 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q467
                                                      have q471 := Oom.fuse_left _ _ _ _ _ _ q449 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q472 := Oom.fuse_cancel _ _ _ _ _ _ q471 q79 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q473 := Oom.fuse_both _ _ _ _ _ _ q472 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q474 := Oom.fuse_neg _ _ _ _ _ _ q473 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q470
                                                      have q475 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q79 (Oom.dot (Int.negSucc 0) (Oom.V c.dH) Oom.dotZ)))) _ q453 q474
                                                      have q476 := Oom.fuse_cancel _ _ _ _ _ _ q457 q79 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q477 := Oom.fuse_both _ _ _ _ _ _ q476 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q478 := Oom.fuse_pos _ _ _ _ _ _ q477 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q475)
                                                      have q479 := Oom.fuse_neg _ _ _ _ _ _ q452 rfl rfl rfl false false q478
                                                      have q480 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q448 q479)
                                                      have q481 := Oom.fuse_cancel _ _ _ _ _ _ q457 (Oom.L c.H) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q482 := Oom.fuse_both _ _ _ _ _ _ q481 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q483 := Oom.fuse_pos _ _ _ _ _ _ q482 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q480
                                                      have q484 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ 20 :)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                                      have q485 := Oom.fuse_right _ _ _ _ _ _ q113 q6 (Int.ofNat 20) (Int.negSucc 0) rfl
                                                      have q486 := Oom.fuse_left _ _ _ _ _ _ q485 q115 (Int.ofNat 20) (Int.ofNat 1) rfl
                                                      have q487 := Oom.fuse_cancel _ _ _ _ _ _ q486 q63 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q488 := Oom.fuse_both _ _ _ _ _ _ q487 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q489 := Oom.fuse_neg _ _ _ _ _ _ q488 rfl rfl rfl false false q369
                                                      have q490 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q491 := Oom.fuse_cancel _ _ _ _ _ _ q490 q6 (Int.negSucc 19) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q492 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q493 := Oom.fuse_both _ _ _ _ _ _ q491 Oom.dotU (Int.negSucc 0)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q492
                                                      have q494 := Oom.fuse_pos _ _ _ _ _ _ q493 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q263
                                                      have q495 := Oom.fuse_cancel _ _ _ _ _ _ q414 q63 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q496 := Oom.fuse_both _ _ _ _ _ _ q495 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q497 := Oom.fuse_neg _ _ _ _ _ _ q496 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q494
                                                      have q498 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q63 (Oom.dot (Int.ofNat 20) q115 Oom.dotZ))))
                                                        (Oom.Miss false q432) _ q484 q489 q497
                                                      have q499 := Oom.fuse_pos _ _ _ _ _ _ q445 rfl rfl rfl true _ q483 (Oom.FM.Forward.toHolds _ _ q498)
                                                      have q500 := Oom.fuse_neg _ _ _ _ _ _ q441 rfl rfl rfl false false q499
                                                      have q501 := Oom.fuse_right _ _ _ _ _ _ q14 q6 (Int.negSucc 19) (Int.negSucc 19) rfl
                                                      have q502 := Oom.fuse_cancel _ _ _ _ _ _ q501 q63 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q503 := Oom.fuse_both _ _ _ _ _ _ q502 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q504 := Oom.fuse_pos _ _ _ _ _ _ q493 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q263
                                                      have q505 := Oom.fuse_pos _ _ _ _ _ _ q503 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q504 (Oom.FM.Forward.toHolds _ _ q138)
                                                      have q506 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q62 (Oom.dot (Int.negSucc 9) (Oom.V c.dJ) (Oom.dot
                                                        (Int.ofNat 20) q6 Oom.dotZ))))) _ q505
                                                      have q507 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q437 q500 q506)
                                                      have q508 := Oom.fuse_cancel _ _ _ _ _ _ q408 q62 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q509 := Oom.fuse_both _ _ _ _ _ _ q508 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q510 := Oom.fuse_pos _ _ _ _ _ _ q509 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q507
                                                      have q511 := Oom.fuse_left _ _ _ _ _ _ q415 q62 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q512 := Oom.fuse_cancel _ _ _ _ _ _ q511 (Oom.L c.q) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q513 := Oom.fuse_both _ _ _ _ _ _ q512 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q514 := Oom.fuse_neg _ _ _ _ _ _ q513 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q510
                                                      have q515 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q429 q514)
                                                      have q516 := Oom.fuse_cancel _ _ _ _ _ _ q408 (Oom.L c.q) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q517 := Oom.fuse_both _ _ _ _ _ _ q516 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q518 := Oom.fuse_pos _ _ _ _ _ _ q517 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q515
                                                      have q519 := Oom.fuse_left _ _ _ _ _ _ q415 (Oom.L c.q) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q520 := Oom.fuse_cancel _ _ _ _ _ _ q519 (Oom.L (Nat.card (Fin c.q))) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q521 := Oom.fuse_both _ _ _ _ _ _ q520 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q522 := Oom.fuse_neg _ _ _ _ _ _ q521 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q518
                                                      have q523 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q426 q522)
                                                      have q524 := Oom.fuse_cancel _ _ _ _ _ _ q408 (Oom.L (Nat.card (Fin c.q))) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q525 := Oom.fuse_both _ _ _ _ _ _ q524 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q526 := Oom.fuse_pos _ _ _ _ _ _ q525 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q523
                                                      have q527 := Oom.fuse_left _ _ _ _ _ _ q415 (Oom.L (Nat.card (Fin c.q))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q528 := Oom.fuse_cancel _ _ _ _ _ _ q527 (Oom.L q2) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q529 := Oom.fuse_both _ _ _ _ _ _ q528 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q530 := Oom.fuse_neg _ _ _ _ _ _ q529 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q526
                                                      have q531 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q422 q530)
                                                      have q532 := Oom.fuse_cancel _ _ _ _ _ _ q408 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q533 := Oom.fuse_both _ _ _ _ _ _ q532 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q534 := Oom.fuse_pos _ _ _ _ _ _ q533 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q531
                                                      have q535 := Oom.fuse_neg _ _ _ _ _ _ q418 rfl rfl rfl true true q534
                                                      have q539 := fun (q1 : Nat.lt q2 (Fintype.card (Y × Fin q3))) => have q413 := (fun (q411 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot
                                                        (Int.negSucc 0) (Oom.L q2) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q11 _ _ rfl) q411) :);
                                                        have q536 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q413 q535) :); have q537 := (Oom.fuse_pos _ _ _ _ _ _ q410 rfl rfl rfl false _ Oom.miss_zero q536 :);
                                                        (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q11 (Oom.dot (Int.ofNat 1) q9 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                           (Oom.eq_le _ _ q4)) q406 q537 :)
                                                      exact Nat.le_of_not_gt q539))).some⟩

lemma placement [Finite B] (start : ℕ) (h : start + strip c ≤ c.innerFill)
    (small : Nat.card B ≤ c.pageCount * strip c) :
    ∃ p : Placement c B, p.start = start := by
  let := Fintype.ofFinite B
  obtain ⟨e⟩ : Nonempty (B ↪ c.Page × Fin (strip c)) :=
    Function.Embedding.nonempty_of_card_le (by (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := Scale.pageCount c
                                                let q3 := strip c
                                                have q4 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Oom.fcard B this))
                                                have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                let q6 := Oom.L c.k
                                                have q7 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                let q8 := Oom.V c.S
                                                have q9 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                let q10 := Oom.V c.dp
                                                have q11 := Oom.fuse_right _ _ _ _ _ _ q9 q10 (Int.ofNat 10007) (Int.negSucc 10006) rfl
                                                let q12 := Oom.V c.dJ
                                                have q13 := Oom.fuse_right _ _ _ _ _ _ q11 q12 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                let q14 := Oom.V c.dT
                                                have q15 := Oom.fuse_right _ _ _ _ _ _ q13 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                let q16 := Oom.V c.h
                                                have q17 := Oom.fuse_right _ _ _ _ _ _ q15 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q18 := Oom.fuse_left _ _ _ _ _ _ q17 (Oom.L (Nat.card B)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                let q19 := Oom.L (Fintype.card B)
                                                have q20 := Oom.fuse_cancel _ _ _ _ _ _ q18 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q22 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q8 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q10 (Int.negSucc 10006) (Int.ofNat 10007) rfl
                                                have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 q12 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                have q27 := Oom.fuse_cancel _ _ _ _ _ _ q26 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 (Oom.L (Nat.card B)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                let q32 := Oom.L (q2 * q3)
                                                let q33 := Oom.L q3
                                                let q34 := Oom.L q2
                                                have q36 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q2 * q3))
                                                have q38 := fun (q31 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 (Oom.dot (Int.ofNat 1) q33 (Oom.dot (Int.ofNat 1) q34 Oom.dotZ))))) (q35 : Oom.Miss false
                                                  (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 Oom.dotZ))) => And.left q36 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q32 _ _ _
                                                  (@Oom.Order.step _ _ q34 q33 _ _ rfl) rfl) q31) q35
                                                have q39 := Oom.fuse_left _ _ _ _ _ _ q17 q34 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q40 := Oom.fuse_left _ _ _ _ _ _ q39 q33 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q32 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q43 := Oom.fuse_left _ _ _ _ _ _ q22 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q44 := Oom.fuse_left _ _ _ _ _ _ q43 q8 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                have q45 := Oom.fuse_both _ _ _ _ _ _ q44 q10 (Int.negSucc 10006) (Int.negSucc 12) (Int.negSucc 10019) rfl
                                                have q46 := Oom.fuse_left _ _ _ _ _ _ q45 q12 (Int.ofNat 10) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
                                                have q47 := Oom.fuse_both _ _ _ _ _ _ q46 q14 (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) rfl
                                                have q48 := Oom.fuse_left _ _ _ _ _ _ q47 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q49 := Oom.fuse_left _ _ _ _ _ _ q48 q34 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q33 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q52 := Oom.fuse_cancel _ _ _ _ _ _ q24 q10 (Int.negSucc 10019) (Int.ofNat 10020) rfl
                                                have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 q12 (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 q14 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 q16 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 q34 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                have q58 := Oom.fuse_right _ _ _ _ _ _ q9 q10 (Int.ofNat 10020) (Int.negSucc 10019) rfl
                                                have q59 := Oom.fuse_right _ _ _ _ _ _ q58 q12 (Int.negSucc 9) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
                                                have q60 := Oom.fuse_right _ _ _ _ _ _ q59 q14 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q61 := Oom.fuse_right _ _ _ _ _ _ q60 q16 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                let q62 := Oom.L (2 * c.k * (c.P / c.q / c.T))
                                                have q63 := Oom.fuse_left _ _ _ _ _ _ q61 q62 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 q34 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                let q67 := Oom.L (c.P / c.q / c.T)
                                                let q68 := Oom.L (2 * c.k)
                                                let q70 := Oom.dot (Int.negSucc 0) q62 Oom.dotZ
                                                have q72 := fun (q66 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q62 (Oom.dot (Int.ofNat 1) q67 (Oom.dot (Int.ofNat 1) q68 Oom.dotZ))))) (q69 : Oom.Miss false
                                                  (Oom.dot (Int.negSucc 0) Oom.dotU q70)) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q62 _ _ _
                                                  (@Oom.Order.step _ _ q68 q67 _ _ rfl) rfl) q66) q69
                                                have q73 := Oom.fuse_left _ _ _ _ _ _ q7 q68 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q74 := Oom.fuse_right _ _ _ _ _ _ q73 q8 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                have q75 := Oom.fuse_right _ _ _ _ _ _ q74 q10 (Int.ofNat 10020) (Int.negSucc 10019) (@Eq.refl ℤ (Int.negSucc 10019))
                                                have q76 := Oom.fuse_right _ _ _ _ _ _ q75 q12 (Int.negSucc 9) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
                                                have q77 := Oom.fuse_right _ _ _ _ _ _ q76 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q78 := Oom.fuse_right _ _ _ _ _ _ q77 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q79 := Oom.fuse_left _ _ _ _ _ _ q78 q67 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q80 := Oom.fuse_cancel _ _ _ _ _ _ q79 q62 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q82 := Oom.fuse_left _ _ _ _ _ _ q43 q68 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 q8 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 q10 (Int.negSucc 10019) (Int.ofNat 10020) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q12 (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q87 := Oom.fuse_cancel _ _ _ _ _ _ q86 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 q67 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                let q92 := Oom.dot (Int.negSucc 0) q68 Oom.dotZ
                                                let q93 := Oom.dot (Int.negSucc 0) Oom.dotU q92
                                                have q94 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 * c.k))
                                                have q96 := fun (q90 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q68 (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))))
                                                  (q91 : Oom.Miss false q93) => And.left q94 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q68 _ _ _ (@Oom.Order.step _ _ _ q6 _ _ rfl) rfl) q90) q91
                                                have q97 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q98 := Oom.fuse_cancel _ _ _ _ _ _ q97 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 q68 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q101 := Oom.fuse_neg _ _ _ _ _ _ q100 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q22 _ _ _ (@Eq.refl ℤ
                                                  (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) rfl rfl rfl _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 rfl)))
                                                have q102 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                                have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q107 := fun (q105 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.k_lower c)
                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q6 _ _ rfl) q105)
                                                have q108 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q109 := Oom.fuse_cancel _ _ _ _ _ _ q108 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q111 := Oom.fuse_cancel _ _ _ _ _ _ q22 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q112 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q113 := Oom.fuse_pos _ _ _ _ _ _ q112 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
                                                have q114 := Oom.fuse_neg _ _ _ _ _ _ q110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q113
                                                have q115 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q107 q114)
                                                have q116 := Oom.fuse_pos _ _ _ _ _ _ q104 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q115
                                                have q117 := Oom.fuse_cancel _ _ _ _ _ _ q7 q68 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
                                                have q119 := Oom.fuse_neg _ _ _ _ _ _ q118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q116
                                                have q120 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q96 q101 q119)
                                                have q121 := Oom.fuse_cancel _ _ _ _ _ _ q23 q68 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                have q123 := Oom.fuse_pos _ _ _ _ _ _ q122 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q120
                                                let q125 := Oom.L c.T
                                                let q126 := Oom.L (c.P / c.q)
                                                let q128 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q67 Oom.dotZ)
                                                have q129 := Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.P / c.q / c.T))
                                                have q131 := fun (q124 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q67 (Oom.dot (Int.negSucc 0) q125 (Oom.dot (Int.ofNat 1) q126 Oom.dotZ)))))
                                                  (q127 : Oom.Miss false q128) => And.left q129 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q67 _ _ _ (@Oom.Order.step _ _ q126 q125 _ _ rfl) rfl) q124) q127
                                                have q132 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                have q133 := Oom.fuse_right _ _ _ _ _ _ q132 q10 (Int.ofNat 10020) (Int.negSucc 10019) rfl
                                                have q134 := Oom.fuse_right _ _ _ _ _ _ q133 q12 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                have q135 := Oom.fuse_right _ _ _ _ _ _ q134 q14 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q136 := Oom.fuse_right _ _ _ _ _ _ q135 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q137 := Oom.fuse_left _ _ _ _ _ _ q136 q126 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q138 := Oom.fuse_left _ _ _ _ _ _ q137 q125 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q139 := Oom.fuse_cancel _ _ _ _ _ _ q138 q67 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q140 := Oom.fuse_both _ _ _ _ _ _ q139 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q141 := Oom.fuse_left _ _ _ _ _ _ q22 q8 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                have q142 := Oom.fuse_left _ _ _ _ _ _ q141 q10 (Int.negSucc 10019) (Int.negSucc 10019) rfl
                                                have q143 := Oom.fuse_left _ _ _ _ _ _ q142 q12 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 q14 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q145 := Oom.fuse_left _ _ _ _ _ _ q144 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q146 := Oom.fuse_left _ _ _ _ _ _ q145 q126 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q147 := Oom.fuse_cancel _ _ _ _ _ _ q146 q125 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q149 := Oom.fuse_cancel _ _ _ _ _ _ q22 q8 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                have q150 := Oom.fuse_cancel _ _ _ _ _ _ q149 q10 (Int.negSucc 10019) (Int.ofNat 10020) rfl
                                                have q151 := Oom.fuse_cancel _ _ _ _ _ _ q150 q12 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                have q152 := Oom.fuse_cancel _ _ _ _ _ _ q151 q16 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q153 := Oom.fuse_cancel _ _ _ _ _ _ q152 q126 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                let q156 := Oom.L c.q
                                                let q157 := Oom.L c.P
                                                let q159 := Oom.dot (Int.negSucc 0) q126 Oom.dotZ
                                                have q161 := fun (q155 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q126 (Oom.dot (Int.negSucc 0) q156 (Oom.dot (Int.ofNat 1) q157 Oom.dotZ)))))
                                                  (q158 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q159)) => And.left (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.P / c.q))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q126 _ _ _
                                                  (@Oom.Order.step _ _ q157 q156 _ _ rfl) rfl) q155) q158
                                                have q162 := Oom.fuse_right _ _ _ _ _ _ q134 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q163 := Oom.fuse_left _ _ _ _ _ _ q162 q157 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q164 := Oom.fuse_left _ _ _ _ _ _ q163 q156 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q165 := Oom.fuse_cancel _ _ _ _ _ _ q164 q126 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q166 := Oom.fuse_both _ _ _ _ _ _ q165 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q167 := Oom.fuse_both _ _ _ _ _ _ q141 q10 (Int.negSucc 10019) (Int.ofNat 20) (Int.negSucc 9999) rfl
                                                have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 q12 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                have q169 := Oom.fuse_left _ _ _ _ _ _ q168 q16 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q170 := Oom.fuse_left _ _ _ _ _ _ q169 q157 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q171 := Oom.fuse_cancel _ _ _ _ _ _ q170 q156 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q173 := Oom.fuse_cancel _ _ _ _ _ _ q149 q10 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q175 := Oom.fuse_cancel _ _ _ _ _ _ q174 q157 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q176 := Oom.fuse_both _ _ _ _ _ _ q175 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                let q177 := 2 ^ c.h
                                                let q178 := Oom.L (q177 * c.h / c.s ^ 4)
                                                have q179 := Oom.fuse_right _ _ _ _ _ _ q132 q10 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                have q180 := Oom.fuse_right _ _ _ _ _ _ q179 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q181 := Oom.fuse_left _ _ _ _ _ _ q180 q178 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q182 := Oom.fuse_cancel _ _ _ _ _ _ q181 q157 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                let q185 := Oom.L (c.s ^ 4)
                                                let q186 := Oom.L (q177 * c.h)
                                                let q188 := Oom.dot (Int.negSucc 0) q178 Oom.dotZ
                                                have q190 := fun (q184 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q178 (Oom.dot (Int.negSucc 0) q185 (Oom.dot (Int.ofNat 1) q186 Oom.dotZ)))))
                                                  (q187 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q188)) => And.left (@Oom.Laws.L_div_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q178 _ _ _
                                                  (@Oom.Order.step _ _ q186 q185 _ _ rfl) rfl) q184) q187
                                                have q191 := Oom.fuse_left _ _ _ _ _ _ q180 q186 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q192 := Oom.fuse_left _ _ _ _ _ _ q191 q185 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q193 := Oom.fuse_cancel _ _ _ _ _ _ q192 q178 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q195 := Oom.fuse_left _ _ _ _ _ _ q149 q10 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                have q196 := Oom.fuse_left _ _ _ _ _ _ q195 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q197 := Oom.fuse_left _ _ _ _ _ _ q196 q186 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 q185 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q200 := Oom.fuse_cancel _ _ _ _ _ _ q22 q10 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q202 := Oom.fuse_cancel _ _ _ _ _ _ q201 q186 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                let q205 := Oom.L c.h
                                                let q207 := Oom.dot (Int.negSucc 0) q186 Oom.dotZ
                                                have q208 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q177 * c.h))
                                                have q210 := fun (q204 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q186 (Oom.dot (Int.ofNat 1) q205 (Oom.dot (Int.ofNat 1) (Oom.L q177) Oom.dotZ)))))
                                                  (q206 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q207)) => And.left q208 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q186 _ _ _ (@Oom.Order.step _ _ _ q205 _ _ rfl) rfl) q204) q206
                                                have q211 := Oom.fuse_right _ _ _ _ _ _ q5 q10 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                have q212 := Oom.fuse_right _ _ _ _ _ _ q211 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q213 := Oom.fuse_left _ _ _ _ _ _ q212 (Oom.L q177) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q214 := Oom.fuse_left _ _ _ _ _ _ q213 q205 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q215 := Oom.fuse_cancel _ _ _ _ _ _ q214 q186 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q217 := Oom.fuse_left _ _ _ _ _ _ q200 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q218 := Oom.fuse_left _ _ _ _ _ _ q217 (Oom.L q177) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q219 := Oom.fuse_cancel _ _ _ _ _ _ q218 q205 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q221 := Oom.fuse_cancel _ _ _ _ _ _ q22 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q222 := Oom.fuse_cancel _ _ _ _ _ _ q221 (Oom.L q177) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q223 := Oom.fuse_both _ _ _ _ _ _ q222 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q224 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q177) (Oom.dot (Int.ofNat 1) q16 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q177))
                                                have q225 := Oom.fuse_pos _ _ _ _ _ _ q223 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q224
                                                have q226 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.h_eq c))
                                                have q227 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                                have q228 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                                                have q229 := Oom.fuse_right _ _ _ _ _ _ q228 q10 (Int.ofNat 10000) (Int.negSucc 0) rfl
                                                let q230 := Oom.L c.p
                                                have q231 := Oom.fuse_left _ _ _ _ _ _ q229 q230 (Int.ofNat 10000) (Int.ofNat 1) rfl
                                                let q232 := Oom.L (c.p ^ shield 10000)
                                                have q233 := Oom.fuse_cancel _ _ _ _ _ _ q231 q232 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q235 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                                have q236 := Oom.fuse_right _ _ _ _ _ _ q5 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q237 := Oom.fuse_left _ _ _ _ _ _ q236 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q238 := Oom.fuse_cancel _ _ _ _ _ _ q237 q230 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q239 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q240 := Oom.fuse_cancel _ _ _ _ _ _ q22 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q241 := Oom.fuse_cancel _ _ _ _ _ _ q240 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q243 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                                have q244 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q10 Oom.dotZ)) :) q243
                                                have q245 := Oom.fuse_pos _ _ _ _ _ _ q242 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q244
                                                have q246 := Oom.fuse_neg _ _ _ _ _ _ q239 rfl rfl rfl false false q245
                                                have q247 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q230 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _ q235 q246
                                                have q248 := Oom.fuse_cancel _ _ _ _ _ _ q240 q230 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q249 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q250 := Oom.fuse_pos _ _ _ _ _ _ q249 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q247)
                                                have q251 := Oom.fuse_neg _ _ _ _ _ _ q234 rfl rfl rfl false false q250
                                                have q252 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                                                have q253 := Oom.fuse_right _ _ _ _ _ _ q252 q8 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                                                have q254 := Oom.fuse_cancel _ _ _ _ _ _ q253 q10 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                                have q255 := Oom.fuse_both _ _ _ _ _ _ q254 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q256 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
                                                have q257 := Oom.fuse_right _ _ _ _ _ _ q256 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                  (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                have q258 := Oom.fuse_cancel _ _ _ _ _ _ q257 q8 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q259 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q262 := fun (q260 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                  Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q260)
                                                have q263 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                have q264 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q263)
                                                have q265 := Oom.fuse_cancel _ _ _ _ _ _ q22 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                have q267 := Oom.fuse_pos _ _ _ _ _ _ q266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q264
                                                have q268 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q269 := Oom.fuse_cancel _ _ _ _ _ _ q268 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                have q271 := Oom.fuse_neg _ _ _ _ _ _ q270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q267
                                                have q272 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q262 q271)
                                                have q273 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                have q274 := Oom.fuse_cancel _ _ _ _ _ _ q273 (Oom.V c.M) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                  (Int.ofNat 0))
                                                have q275 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                have q276 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q275
                                                have q277 := Oom.fuse_pos _ _ _ _ _ _ q276 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q272
                                                let q279 := Oom.V (shield 1000000000000000000 * c.dS)
                                                have q281 := fun (q278 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) q279 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q279 q8 _ _ rfl) q278)
                                                have q282 := Oom.fuse_right _ _ _ _ _ _ q5 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                have q283 := Oom.fuse_left _ _ _ _ _ _ q282 q279 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q284 := Oom.fuse_cancel _ _ _ _ _ _ q283 q8 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q285 := Oom.fuse_both _ _ _ _ _ _ q284 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q286 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                have q287 := Oom.fuse_right _ _ _ _ _ _ q286 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                                have q288 := Oom.fuse_left _ _ _ _ _ _ q287 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                                have q289 := Oom.fuse_cancel _ _ _ _ _ _ q288 q279 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q290 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                let q292 := Oom.V (shield 1000000000000000000 * c.R)
                                                have q294 := fun (q291 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q292 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q292 _ _ _ rfl) q291)
                                                have q295 := Oom.fuse_right _ _ _ _ _ _ q5 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                                have q296 := Oom.fuse_left _ _ _ _ _ _ q295 q292 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q297 := Oom.fuse_cancel _ _ _ _ _ _ q296 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q298 := Oom.fuse_both _ _ _ _ _ _ q297 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q299 := Oom.fuse_right _ _ _ _ _ _ q286 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                have q300 := Oom.fuse_left _ _ _ _ _ _ q299 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                                have q301 := Oom.fuse_cancel _ _ _ _ _ _ q300 q292 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q302 := Oom.fuse_both _ _ _ _ _ _ q301 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                let q304 := Oom.V (shield 1000000000000000000 * c.R0)
                                                have q306 := fun (q303 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q304 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q304 _ _ _ rfl) q303)
                                                have q307 := Oom.fuse_right _ _ _ _ _ _ q5 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                have q308 := Oom.fuse_left _ _ _ _ _ _ q307 q304 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q309 := Oom.fuse_cancel _ _ _ _ _ _ q308 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q310 := Oom.fuse_both _ _ _ _ _ _ q309 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q311 := Oom.fuse_right _ _ _ _ _ _ q286 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                have q312 := Oom.fuse_left _ _ _ _ _ _ q311 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                have q313 := Oom.fuse_cancel _ _ _ _ _ _ q312 q304 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q314 := Oom.fuse_both _ _ _ _ _ _ q313 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q317 := fun (q315 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.M)) Oom.dotZ)))) =>
                                                  Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q315)
                                                have q318 := Oom.fuse_right _ _ _ _ _ _ q5 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                have q319 := Oom.fuse_left _ _ _ _ _ _ q318 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q320 := Oom.fuse_cancel _ _ _ _ _ _ q319 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q321 := Oom.fuse_both _ _ _ _ _ _ q320 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q322 := Oom.fuse_cancel _ _ _ _ _ _ q22 (Oom.V c.M) (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q325 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.M)) (Oom.dot (Int.negSucc 999999999999999999)
                                                  (Oom.V c.M) Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                have q326 := Oom.fuse_pos _ _ _ _ _ _ q324 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q325
                                                have q327 := Oom.fuse_neg _ _ _ _ _ _ q321 rfl rfl rfl false false q326
                                                have q328 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q317 q327)
                                                have q329 := Oom.fuse_cancel _ _ _ _ _ _ q322 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q330 := Oom.fuse_both _ _ _ _ _ _ q329 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q331 := Oom.fuse_pos _ _ _ _ _ _ q330 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q328
                                                have q332 := Oom.fuse_neg _ _ _ _ _ _ q314 rfl rfl rfl false false q331
                                                have q333 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q304 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                  (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q332
                                                have q334 := Oom.fuse_cancel _ _ _ _ _ _ q22 (Oom.V c.M) (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                have q335 := Oom.fuse_cancel _ _ _ _ _ _ q334 q304 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q337 := Oom.fuse_pos _ _ _ _ _ _ q336 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q333)
                                                have q338 := Oom.fuse_neg _ _ _ _ _ _ q310 rfl rfl rfl false false q337
                                                have q339 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q306 q338)
                                                have q340 := Oom.fuse_cancel _ _ _ _ _ _ q334 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q342 := Oom.fuse_pos _ _ _ _ _ _ q341 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q339
                                                have q343 := Oom.fuse_neg _ _ _ _ _ _ q302 rfl rfl rfl false false q342
                                                have q344 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q292 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                  (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q343
                                                have q345 := Oom.fuse_cancel _ _ _ _ _ _ q22 (Oom.V c.M) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                  (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                have q346 := Oom.fuse_cancel _ _ _ _ _ _ q345 q292 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q347 := Oom.fuse_both _ _ _ _ _ _ q346 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q348 := Oom.fuse_pos _ _ _ _ _ _ q347 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q344)
                                                have q349 := Oom.fuse_neg _ _ _ _ _ _ q298 rfl rfl rfl false false q348
                                                have q350 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q294 q349)
                                                have q351 := Oom.fuse_cancel _ _ _ _ _ _ q345 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q352 := Oom.fuse_both _ _ _ _ _ _ q351 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q353 := Oom.fuse_pos _ _ _ _ _ _ q352 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q350
                                                have q354 := Oom.fuse_neg _ _ _ _ _ _ q290 rfl rfl rfl false false q353
                                                have q355 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q279 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                  (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q354
                                                have q356 := Oom.fuse_cancel _ _ _ _ _ _ q22 (Oom.V c.M) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 q279 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q358 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q359 := Oom.fuse_pos _ _ _ _ _ _ q358 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q355)
                                                have q360 := Oom.fuse_neg _ _ _ _ _ _ q285 rfl rfl rfl false false q359
                                                have q361 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q281 q360)
                                                have q362 := Oom.fuse_pos _ _ _ _ _ _ q259 rfl rfl rfl true _ q277 q361
                                                have q365 := fun (q363 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) =>
                                                  Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q10 _ _ rfl) q363)
                                                have q366 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                have q367 := Oom.fuse_left _ _ _ _ _ _ q366 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q368 := Oom.fuse_cancel _ _ _ _ _ _ q367 q10 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q369 := Oom.fuse_both _ _ _ _ _ _ q368 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q370 := Oom.fuse_cancel _ _ _ _ _ _ q22 q8 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                have q371 := Oom.fuse_cancel _ _ _ _ _ _ q370 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q372 := Oom.fuse_both _ _ _ _ _ _ q371 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q373 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q8 Oom.dotZ)))
                                                  (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                have q374 := Oom.fuse_pos _ _ _ _ _ _ q372 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q373
                                                have q375 := Oom.fuse_neg _ _ _ _ _ _ q369 rfl rfl rfl false false q374
                                                have q376 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q365 q375)
                                                have q377 := Oom.fuse_pos _ _ _ _ _ _ q255 rfl rfl rfl true _ q362 q376
                                                have q378 := Oom.fuse_cancel _ _ _ _ _ _ q211 q232 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q379 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q380 := Oom.fuse_neg _ _ _ _ _ _ q379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q377
                                                let q381 := Oom.dot (Int.negSucc 0) q232 Oom.dotZ
                                                have q382 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q232 (Oom.dot (Int.ofNat 10000) q230 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU q381)) _ q227 q251 q380
                                                have q383 := Oom.fuse_cancel _ _ _ _ _ _ q200 q232 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q384 := Oom.fuse_both _ _ _ _ _ _ q383 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q385 := Oom.fuse_pos _ _ _ _ _ _ q384 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q382)
                                                have q386 := Oom.fuse_left _ _ _ _ _ _ q211 q232 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q387 := Oom.fuse_cancel _ _ _ _ _ _ q386 q205 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q388 := Oom.fuse_both _ _ _ _ _ _ q387 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q389 := Oom.fuse_neg _ _ _ _ _ _ q388 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q385
                                                have q390 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q205 (Oom.dot (Int.ofNat 1) q232 Oom.dotZ)))) _ q226 q389
                                                have q391 := Oom.fuse_pos _ _ _ _ _ _ q220 rfl rfl rfl true _ q225 (Oom.FM.Forward.toHolds _ _ q390)
                                                have q392 := Oom.fuse_neg _ _ _ _ _ _ q216 rfl rfl rfl false false q391
                                                have q393 := Oom.fuse_left _ _ _ _ _ _ q22 q10 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                have q394 := Oom.fuse_right _ _ _ _ _ _ q393 q14 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                have q395 := Oom.fuse_cancel _ _ _ _ _ _ q394 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q396 := Oom.fuse_both _ _ _ _ _ _ q395 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q397 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                                                have q398 := Oom.fuse_left _ _ _ _ _ _ q397 q10 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                have q399 := Oom.fuse_right _ _ _ _ _ _ q398 q12 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                have q400 := Oom.fuse_cancel _ _ _ _ _ _ q399 q14 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                                have q401 := Oom.fuse_both _ _ _ _ _ _ q400 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q402 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                                                have q403 := Oom.fuse_both _ _ _ _ _ _ q402 q10 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                                have q404 := Oom.fuse_cancel _ _ _ _ _ _ q403 q12 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q405 := Oom.fuse_both _ _ _ _ _ _ q404 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q406 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                                                have q407 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999)
                                                have q408 := Oom.fuse_right _ _ _ _ _ _ q406 q8 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q407
                                                have q409 := Oom.fuse_cancel _ _ _ _ _ _ q408 q10 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q410 := Oom.fuse_both _ _ _ _ _ _ q409 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q411 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000) (Int.ofNat 1)
                                                have q412 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                have q413 := Oom.fuse_right _ _ _ _ _ _ q411 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                  (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q412
                                                have q414 := Oom.fuse_cancel _ _ _ _ _ _ q413 q8 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q415 := Oom.fuse_both _ _ _ _ _ _ q414 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q416 := Oom.fuse_nil (Int.ofNat 1)
                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                have q417 := Oom.fuse_cancel _ _ _ _ _ _ q416 (Oom.V c.M)
                                                  (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                  (Int.ofNat 0))
                                                have q418 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                have q419 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q418
                                                have q420 := Oom.fuse_pos _ _ _ _ _ _ q419 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q272
                                                have q421 := Oom.fuse_pos _ _ _ _ _ _ q415 rfl rfl rfl true _ q420 q361
                                                have q422 := Oom.fuse_pos _ _ _ _ _ _ q410 rfl rfl rfl true _ q421 q376
                                                have q425 := fun (q423 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) =>
                                                  Oom.Laws.V_le _ _ (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q12 _ _ rfl) q423)
                                                have q426 := Oom.fuse_right _ _ _ _ _ _ q5 q10 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                have q427 := Oom.fuse_left _ _ _ _ _ _ q426 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q428 := Oom.fuse_cancel _ _ _ _ _ _ q427 q12 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q429 := Oom.fuse_both _ _ _ _ _ _ q428 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q430 := Oom.fuse_cancel _ _ _ _ _ _ q22 q10 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                have q431 := Oom.fuse_cancel _ _ _ _ _ _ q430 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q432 := Oom.fuse_both _ _ _ _ _ _ q431 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q433 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot
                                                  (Int.negSucc 999999999999999999) q10 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                have q434 := Oom.fuse_pos _ _ _ _ _ _ q432 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q433
                                                have q435 := Oom.fuse_neg _ _ _ _ _ _ q429 rfl rfl rfl false false q434
                                                have q436 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q425 q435)
                                                have q437 := Oom.fuse_pos _ _ _ _ _ _ q405 rfl rfl rfl true _ q422 q436
                                                have q440 := fun (q438 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q14 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dJ)) Oom.dotZ)))) =>
                                                  Oom.Laws.V_le _ _ (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q14 _ _ rfl) q438)
                                                have q441 := Oom.fuse_right _ _ _ _ _ _ q5 q12 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                have q442 := Oom.fuse_left _ _ _ _ _ _ q441 (Oom.V (shield 1000000000000000000 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q443 := Oom.fuse_cancel _ _ _ _ _ _ q442 q14 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q444 := Oom.fuse_both _ _ _ _ _ _ q443 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q445 := Oom.fuse_cancel _ _ _ _ _ _ q22 q12 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                have q446 := Oom.fuse_cancel _ _ _ _ _ _ q445 (Oom.V (shield 1000000000000000000 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q447 := Oom.fuse_both _ _ _ _ _ _ q446 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q448 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dJ)) (Oom.dot
                                                  (Int.negSucc 999999999999999999) q12 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                have q449 := Oom.fuse_pos _ _ _ _ _ _ q447 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q448
                                                have q450 := Oom.fuse_neg _ _ _ _ _ _ q444 rfl rfl rfl false false q449
                                                have q451 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q440 q450)
                                                have q452 := Oom.fuse_pos _ _ _ _ _ _ q401 rfl rfl rfl true _ q437 q451
                                                have q455 := fun (q453 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dT)) Oom.dotZ)))) =>
                                                  Oom.Laws.V_le _ _ (Scale.h_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q16 _ _ rfl) q453)
                                                have q456 := Oom.fuse_right _ _ _ _ _ _ q5 q14 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                have q457 := Oom.fuse_left _ _ _ _ _ _ q456 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q458 := Oom.fuse_cancel _ _ _ _ _ _ q457 q16 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q459 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q460 := Oom.fuse_cancel _ _ _ _ _ _ q22 q14 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                have q461 := Oom.fuse_cancel _ _ _ _ _ _ q460 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q462 := Oom.fuse_both _ _ _ _ _ _ q461 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q463 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dT)) (Oom.dot
                                                  (Int.negSucc 999999999999999999) q14 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                have q464 := Oom.fuse_pos _ _ _ _ _ _ q462 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q463
                                                have q465 := Oom.fuse_neg _ _ _ _ _ _ q459 rfl rfl rfl false false q464
                                                have q466 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q455 q465)
                                                have q467 := Oom.fuse_pos _ _ _ _ _ _ q396 rfl rfl rfl true _ q452 q466
                                                have q468 := Oom.fuse_cancel _ _ _ _ _ _ q212 q186 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q469 := Oom.fuse_both _ _ _ _ _ _ q468 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q470 := Oom.fuse_neg _ _ _ _ _ _ q469 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q467
                                                have q471 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q210 q392 q470)
                                                have q472 := Oom.fuse_pos _ _ _ _ _ _ q203 rfl rfl rfl true _ Oom.miss_zero q471
                                                have q473 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                have q474 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                                                have q475 := Oom.fuse_right _ _ _ _ _ _ q474 q8 (Int.negSucc 3) (Int.ofNat 1) rfl
                                                have q476 := Oom.fuse_left _ _ _ _ _ _ q475 (Oom.L c.s) (Int.negSucc 3) (Int.negSucc 0) rfl
                                                have q477 := Oom.fuse_cancel _ _ _ _ _ _ q476 q185 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q478 := Oom.fuse_both _ _ _ _ _ _ q477 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q481 := fun (q479 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.s) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                                  (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q479)
                                                have q482 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q483 := Oom.fuse_left _ _ _ _ _ _ q482 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q484 := Oom.fuse_cancel _ _ _ _ _ _ q483 (Oom.L c.s) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q485 := Oom.fuse_both _ _ _ _ _ _ q484 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q486 := Oom.fuse_cancel _ _ _ _ _ _ q22 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q487 := Oom.fuse_cancel _ _ _ _ _ _ q486 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q488 := Oom.fuse_both _ _ _ _ _ _ q487 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q489 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
                                                have q490 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) q8 Oom.dotZ)) :) q489
                                                have q491 := Oom.fuse_pos _ _ _ _ _ _ q488 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q490
                                                have q492 := Oom.fuse_neg _ _ _ _ _ _ q485 rfl rfl rfl false false q491
                                                have q493 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q481 q492)
                                                have q494 := Oom.fuse_cancel _ _ _ _ _ _ q486 (Oom.L c.s) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q495 := Oom.fuse_both _ _ _ _ _ _ q494 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q496 := Oom.fuse_pos _ _ _ _ _ _ q495 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q493
                                                have q497 := Oom.fuse_neg _ _ _ _ _ _ q478 rfl rfl rfl false false q496
                                                have q498 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q185 (Oom.dot (Int.negSucc 3) (Oom.L c.s) Oom.dotZ)))) _ q473 q497
                                                have q499 := Oom.fuse_pos _ _ _ _ _ _ q199 rfl rfl rfl true _ q472 (Oom.FM.Forward.toHolds _ _ q498)
                                                have q500 := Oom.fuse_neg _ _ _ _ _ _ q194 rfl rfl rfl false false q499
                                                have q501 := Oom.fuse_left _ _ _ _ _ _ q141 q10 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                have q502 := Oom.fuse_right _ _ _ _ _ _ q501 q14 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                have q503 := Oom.fuse_cancel _ _ _ _ _ _ q502 q16 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q504 := Oom.fuse_both _ _ _ _ _ _ q503 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q505 := Oom.fuse_left _ _ _ _ _ _ q397 q8 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                have q506 := Oom.fuse_left _ _ _ _ _ _ q505 q10 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                have q507 := Oom.fuse_right _ _ _ _ _ _ q506 q12 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                have q508 := Oom.fuse_cancel _ _ _ _ _ _ q507 q14 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q509 := Oom.fuse_both _ _ _ _ _ _ q508 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q510 := Oom.fuse_left _ _ _ _ _ _ q402 q8 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                have q511 := Oom.fuse_both _ _ _ _ _ _ q510 q10 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                                have q512 := Oom.fuse_cancel _ _ _ _ _ _ q511 q12 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q513 := Oom.fuse_both _ _ _ _ _ _ q512 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q514 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                                                have q515 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                have q516 := Oom.fuse_right _ _ _ _ _ _ q514 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                  (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q515
                                                have q517 := Oom.fuse_cancel _ _ _ _ _ _ q516 q8 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q518 := Oom.fuse_both _ _ _ _ _ _ q517 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q519 := Oom.fuse_nil (Int.ofNat 1)
                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                have q520 := Oom.fuse_cancel _ _ _ _ _ _ q519 (Oom.V c.M)
                                                  (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                  (Int.ofNat 0))
                                                have q521 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                have q522 := Oom.fuse_both _ _ _ _ _ _ q520 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q521
                                                have q523 := Oom.fuse_pos _ _ _ _ _ _ q522 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q272
                                                have q524 := Oom.fuse_pos _ _ _ _ _ _ q518 rfl rfl rfl true _ q523 q361
                                                have q525 := Oom.fuse_both _ _ _ _ _ _ q406 q8 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
                                                have q526 := Oom.fuse_cancel _ _ _ _ _ _ q525 q10 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q527 := Oom.fuse_both _ _ _ _ _ _ q526 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q528 := Oom.fuse_pos _ _ _ _ _ _ q527 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q524 q376
                                                have q529 := Oom.fuse_pos _ _ _ _ _ _ q513 rfl rfl rfl true _ q528 q436
                                                have q530 := Oom.fuse_pos _ _ _ _ _ _ q509 rfl rfl rfl true _ q529 q451
                                                have q531 := Oom.fuse_pos _ _ _ _ _ _ q504 rfl rfl rfl true _ q530 q466
                                                have q532 := Oom.fuse_cancel _ _ _ _ _ _ q180 q178 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q533 := Oom.fuse_both _ _ _ _ _ _ q532 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q534 := Oom.fuse_neg _ _ _ _ _ _ q533 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q531
                                                have q535 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q190 q500 q534)
                                                have q536 := Oom.fuse_cancel _ _ _ _ _ _ q174 q178 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q537 := Oom.fuse_both _ _ _ _ _ _ q536 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q538 := Oom.fuse_pos _ _ _ _ _ _ q537 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q535
                                                have q539 := Oom.fuse_neg _ _ _ _ _ _ q183 rfl rfl rfl false false q538
                                                have q540 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q157 (Oom.dot (Int.ofNat 1) q178 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                  (@Oom.eq_le _ _ (@Scale.P_eq c))) q539
                                                have q541 := Oom.fuse_pos _ _ _ _ _ _ q176 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q540)
                                                let q543 := Oom.L (c.H / c.p ^ 20)
                                                let q544 := Oom.dot (Int.negSucc 0) q543 Oom.dotZ
                                                have q546 := fun (q542 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q156 q544))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.q_eq c)))
                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q543 q156 _ q544 rfl) q542)
                                                have q547 := Oom.fuse_right _ _ _ _ _ _ q5 q10 (Int.ofNat 20) (Int.negSucc 19) rfl
                                                have q548 := Oom.fuse_right _ _ _ _ _ _ q547 q12 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                have q549 := Oom.fuse_left _ _ _ _ _ _ q548 q543 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q550 := Oom.fuse_cancel _ _ _ _ _ _ q549 q156 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q551 := Oom.fuse_both _ _ _ _ _ _ q550 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q552 := Oom.fuse_cancel _ _ _ _ _ _ q22 q10 (Int.negSucc 19) (Int.ofNat 20) rfl
                                                have q553 := Oom.fuse_cancel _ _ _ _ _ _ q552 q12 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                have q554 := Oom.fuse_cancel _ _ _ _ _ _ q553 q543 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q555 := Oom.fuse_both _ _ _ _ _ _ q554 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                let q557 := Oom.L (c.p ^ 20)
                                                let q559 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q557 Oom.dotZ)
                                                have q560 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                                have q561 := Oom.binary_eq _ _ (Scale.H_eq c) (Binary.pow c.dH q560)
                                                have q562 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q560)
                                                have q564 := fun (q556 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q543 (Oom.dot (Int.ofNat 1) q557 (Oom.dot (Int.negSucc 0) (Oom.L c.H) Oom.dotZ)))))
                                                  (q558 : Oom.Miss false q559) => Oom.Laws.L_div_exact _ _ _ rfl q561 (Binary.pow 20 q562) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q543 _ _ _
                                                  (@Oom.Order.step _ _ _ q557 _ _ rfl) rfl) q556) q558
                                                have q565 := Oom.fuse_left _ _ _ _ _ _ q548 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q566 := Oom.fuse_left _ _ _ _ _ _ q565 q557 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q567 := Oom.fuse_cancel _ _ _ _ _ _ q566 q543 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q568 := Oom.fuse_both _ _ _ _ _ _ q567 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q569 := Oom.fuse_left _ _ _ _ _ _ q552 q12 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                have q570 := Oom.fuse_left _ _ _ _ _ _ q569 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q571 := Oom.fuse_cancel _ _ _ _ _ _ q570 q557 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q572 := Oom.fuse_both _ _ _ _ _ _ q571 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                let q574 := Oom.L (2 ^ c.dH)
                                                have q576 := fun (q573 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) q574 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                  (Oom.eq_bwd _ _ (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q574 _ _ _ rfl) q573)
                                                have q577 := Oom.fuse_right _ _ _ _ _ _ q5 q12 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                have q578 := Oom.fuse_left _ _ _ _ _ _ q577 q574 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q579 := Oom.fuse_cancel _ _ _ _ _ _ q578 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q580 := Oom.fuse_both _ _ _ _ _ _ q579 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q581 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH :))
                                                have q584 := fun (q582 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dH) (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                  (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q582)
                                                have q585 := Oom.fuse_cancel _ _ _ _ _ _ q22 q12 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                have q586 := Oom.fuse_cancel _ _ _ _ _ _ q585 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q587 := Oom.fuse_both _ _ _ _ _ _ q586 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q588 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                have q589 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (10 * c.dJ)) (Oom.dot (Int.negSucc 9) q12 Oom.dotZ))) q588
                                                have q590 := Oom.fuse_pos _ _ _ _ _ _ q587 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q589
                                                have q591 := Oom.fuse_left _ _ _ _ _ _ q577 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q592 := Oom.fuse_cancel _ _ _ _ _ _ q591 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q593 := Oom.fuse_both _ _ _ _ _ _ q592 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q594 := Oom.fuse_neg _ _ _ _ _ _ q593 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q590
                                                have q595 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q584 q594)
                                                have q596 := Oom.fuse_cancel _ _ _ _ _ _ q585 (Oom.V c.dH) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q597 := Oom.fuse_both _ _ _ _ _ _ q596 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q598 := Oom.fuse_pos _ _ _ _ _ _ q597 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q595
                                                have q599 := Oom.fuse_left _ _ _ _ _ _ q577 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q600 := Oom.fuse_cancel _ _ _ _ _ _ q599 q574 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q601 := Oom.fuse_both _ _ _ _ _ _ q600 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q602 := Oom.fuse_neg _ _ _ _ _ _ q601 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q598
                                                have q603 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q574 (Oom.dot (Int.negSucc 0) (Oom.V c.dH) Oom.dotZ)))) _ q581 q602
                                                have q604 := Oom.fuse_cancel _ _ _ _ _ _ q585 q574 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q605 := Oom.fuse_both _ _ _ _ _ _ q604 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q606 := Oom.fuse_pos _ _ _ _ _ _ q605 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q603)
                                                have q607 := Oom.fuse_neg _ _ _ _ _ _ q580 rfl rfl rfl false false q606
                                                have q608 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q576 q607)
                                                have q609 := Oom.fuse_cancel _ _ _ _ _ _ q585 (Oom.L c.H) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q610 := Oom.fuse_both _ _ _ _ _ _ q609 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q611 := Oom.fuse_pos _ _ _ _ _ _ q610 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q608
                                                have q612 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ 20 :)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                                have q613 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20)
                                                have q614 := Oom.fuse_right _ _ _ _ _ _ q613 q10 (Int.ofNat 20) (Int.negSucc 0) rfl
                                                have q615 := Oom.fuse_left _ _ _ _ _ _ q614 q230 (Int.ofNat 20) (Int.ofNat 1) rfl
                                                have q616 := Oom.fuse_cancel _ _ _ _ _ _ q615 q557 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q617 := Oom.fuse_both _ _ _ _ _ _ q616 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q618 := Oom.fuse_neg _ _ _ _ _ _ q617 rfl rfl rfl false false q250
                                                have q619 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20) (Int.ofNat 1)
                                                have q620 := Oom.fuse_right _ _ _ _ _ _ q619 q8 (Int.negSucc 999999999999999999) (Int.negSucc 19999999999999999999) rfl
                                                have q621 := Oom.fuse_cancel _ _ _ _ _ _ q620 q10 (Int.negSucc 19) (Int.ofNat 1) rfl
                                                have q622 := Oom.fuse_both _ _ _ _ _ _ q621 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q623 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000) (Int.ofNat 1)
                                                have q624 := Oom.fuse_right _ _ _ _ _ _ q623 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                  (Int.negSucc 19999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                have q625 := Oom.fuse_cancel _ _ _ _ _ _ q624 q8 (Int.negSucc 19999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q626 := Oom.fuse_both _ _ _ _ _ _ q625 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q627 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                have q628 := Oom.fuse_cancel _ _ _ _ _ _ q627 (Oom.V c.M) (Int.negSucc 19999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                  (Int.ofNat 0))
                                                have q629 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                have q630 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q629
                                                have q631 := Oom.fuse_pos _ _ _ _ _ _ q630 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q272
                                                have q632 := Oom.fuse_pos _ _ _ _ _ _ q626 rfl rfl rfl true _ q631 q361
                                                have q633 := Oom.fuse_pos _ _ _ _ _ _ q622 rfl rfl rfl true _ q632 q376
                                                have q634 := Oom.fuse_cancel _ _ _ _ _ _ q547 q557 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q635 := Oom.fuse_both _ _ _ _ _ _ q634 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q636 := Oom.fuse_neg _ _ _ _ _ _ q635 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q633
                                                have q637 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q557 (Oom.dot (Int.ofNat 20) q230 Oom.dotZ)))) (Oom.Miss false q559) _ q612 q618 q636
                                                have q638 := Oom.fuse_pos _ _ _ _ _ _ q572 rfl rfl rfl true _ q611 (Oom.FM.Forward.toHolds _ _ q637)
                                                have q639 := Oom.fuse_neg _ _ _ _ _ _ q568 rfl rfl rfl false false q638
                                                have q640 := Oom.fuse_pos _ _ _ _ _ _ q622 rfl rfl rfl false _ (@Oom.fuse_pos _ _ _ _ _ _ q626 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _
                                                  (@Oom.fuse_pos _ _ _ _ _ _ q630 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.miss_neg _ _ (@Eq.refl Bool true)) q272) q361) q376
                                                have q641 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ 20 :)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                                have q642 := Oom.fuse_right _ _ _ _ _ _ q613 q10 (Int.negSucc 19) (Int.ofNat 1) rfl
                                                have q643 := Oom.fuse_left _ _ _ _ _ _ q642 q230 (Int.negSucc 19) (Int.negSucc 0) rfl
                                                have q644 := Oom.fuse_cancel _ _ _ _ _ _ q643 q557 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q645 := Oom.fuse_both _ _ _ _ _ _ q644 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q648 := fun (q646 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q230 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                                  (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q230 _ _ rfl) q646)
                                                have q649 := Oom.fuse_right _ _ _ _ _ _ q5 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q650 := Oom.fuse_left _ _ _ _ _ _ q649 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q651 := Oom.fuse_cancel _ _ _ _ _ _ q650 q230 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q652 := Oom.fuse_both _ _ _ _ _ _ q651 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q653 := Oom.fuse_cancel _ _ _ _ _ _ q22 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q654 := Oom.fuse_cancel _ _ _ _ _ _ q653 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q655 := Oom.fuse_both _ _ _ _ _ _ q654 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q656 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                                have q657 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q10 Oom.dotZ)) :) q656
                                                have q658 := Oom.fuse_pos _ _ _ _ _ _ q655 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q657
                                                have q659 := Oom.fuse_neg _ _ _ _ _ _ q652 rfl rfl rfl false false q658
                                                have q660 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q648 q659)
                                                have q661 := Oom.fuse_cancel _ _ _ _ _ _ q653 q230 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q662 := Oom.fuse_both _ _ _ _ _ _ q661 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q663 := Oom.fuse_pos _ _ _ _ _ _ q662 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q660
                                                have q664 := Oom.fuse_neg _ _ _ _ _ _ q645 rfl rfl rfl false false q663
                                                have q665 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q557 (Oom.dot (Int.negSucc 19) q230 Oom.dotZ)))) _ q641 q664
                                                have q666 := Oom.fuse_right _ _ _ _ _ _ q22 q10 (Int.negSucc 19) (Int.negSucc 19) rfl
                                                have q667 := Oom.fuse_cancel _ _ _ _ _ _ q666 q557 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q668 := Oom.fuse_both _ _ _ _ _ _ q667 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q669 := Oom.fuse_pos _ _ _ _ _ _ q668 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q640 (Oom.FM.Forward.toHolds _ _ q665)
                                                have q670 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q543 (Oom.dot (Int.negSucc 9) q12 (Oom.dot (Int.ofNat 20) q10 Oom.dotZ))))) _ q669
                                                have q671 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q564 q639 q670)
                                                have q672 := Oom.fuse_pos _ _ _ _ _ _ q555 rfl rfl rfl true _ Oom.miss_zero q671
                                                have q673 := Oom.fuse_neg _ _ _ _ _ _ q551 rfl rfl rfl false false q672
                                                have q674 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q546 q673)
                                                have q675 := Oom.fuse_pos _ _ _ _ _ _ q172 rfl rfl rfl true _ q541 q674
                                                have q676 := Oom.fuse_neg _ _ _ _ _ _ q166 rfl rfl rfl false false q675
                                                have q677 := Oom.fuse_left _ _ _ _ _ _ q505 q10 (Int.negSucc 10019) (Int.negSucc 10019) rfl
                                                have q678 := Oom.fuse_both _ _ _ _ _ _ q677 q12 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999989) rfl
                                                have q679 := Oom.fuse_cancel _ _ _ _ _ _ q678 q14 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q680 := Oom.fuse_both _ _ _ _ _ _ q679 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q681 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999990) (Int.ofNat 1)
                                                have q682 := Oom.fuse_left _ _ _ _ _ _ q681 q8 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                have q683 := Oom.fuse_both _ _ _ _ _ _ q682 q10 (Int.negSucc 10019) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999990000000000000010019) rfl
                                                have q684 := Oom.fuse_cancel _ _ _ _ _ _ q683 q12 (Int.negSucc 999999999999999999999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q685 := Oom.fuse_both _ _ _ _ _ _ q684 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q686 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999990000000000000010020) (Int.ofNat 1)
                                                have q687 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999990000000000000010019999999999999999995)
                                                have q688 := Oom.fuse_both _ _ _ _ _ _ q686 q8 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999990000000000000010019999999999999999995) q687
                                                have q689 := Oom.fuse_cancel _ _ _ _ _ _ q688 q10 (Int.negSucc 999999999999999999999999999999999990000000000000010019) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q690 := Oom.fuse_both _ _ _ _ _ _ q689 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q691 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999990000000000000010019999999999999999996) (Int.ofNat 1)
                                                have q692 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999990000000000000010019999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                have q693 := Oom.fuse_right _ _ _ _ _ _ q691 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                  (Int.negSucc 999999999999999999999999999999999990000000000000010019999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q692
                                                have q694 := Oom.fuse_cancel _ _ _ _ _ _ q693 q8 (Int.negSucc 999999999999999999999999999999999990000000000000010019999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q695 := Oom.fuse_both _ _ _ _ _ _ q694 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q696 := Oom.fuse_nil (Int.ofNat 1)
                                                  (Int.ofNat 999999999999999999999999999999999990000000000000010019999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  (Int.ofNat 999999999999999999999999999999999990000000000000010019999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                have q697 := Oom.fuse_cancel _ _ _ _ _ _ q696 (Oom.V c.M)
                                                  (Int.negSucc 999999999999999999999999999999999990000000000000010019999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                  (Int.ofNat 0))
                                                have q698 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999990000000000000010019999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                have q699 := Oom.fuse_both _ _ _ _ _ _ q697 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q698
                                                have q700 := Oom.fuse_pos _ _ _ _ _ _ q699 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q272
                                                have q701 := Oom.fuse_pos _ _ _ _ _ _ q695 rfl rfl rfl true _ q700 q361
                                                have q702 := Oom.fuse_pos _ _ _ _ _ _ q690 rfl rfl rfl true _ q701 q376
                                                have q703 := Oom.fuse_pos _ _ _ _ _ _ q685 rfl rfl rfl true _ q702 q436
                                                have q704 := Oom.fuse_pos _ _ _ _ _ _ q680 rfl rfl rfl true _ q703 q451
                                                have q705 := Oom.fuse_right _ _ _ _ _ _ q143 q14 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                have q706 := Oom.fuse_cancel _ _ _ _ _ _ q705 q16 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q707 := Oom.fuse_both _ _ _ _ _ _ q706 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q708 := Oom.fuse_pos _ _ _ _ _ _ q707 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q704 q466
                                                have q709 := Oom.fuse_cancel _ _ _ _ _ _ q162 q126 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q710 := Oom.fuse_both _ _ _ _ _ _ q709 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q711 := Oom.fuse_neg _ _ _ _ _ _ q710 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q708
                                                have q712 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q161 q676 q711)
                                                have q713 := Oom.fuse_pos _ _ _ _ _ _ q154 rfl rfl rfl true _ Oom.miss_zero q712
                                                have q716 := fun (q714 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q125 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                                  (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q125 _ _ rfl) q714)
                                                have q717 := Oom.fuse_right _ _ _ _ _ _ q5 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q718 := Oom.fuse_left _ _ _ _ _ _ q717 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q719 := Oom.fuse_cancel _ _ _ _ _ _ q718 q125 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q720 := Oom.fuse_both _ _ _ _ _ _ q719 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q721 := Oom.fuse_cancel _ _ _ _ _ _ q22 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q722 := Oom.fuse_cancel _ _ _ _ _ _ q721 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q723 := Oom.fuse_both _ _ _ _ _ _ q722 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q724 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                                                have q725 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.negSucc 0) q14 Oom.dotZ)) :) q724
                                                have q726 := Oom.fuse_pos _ _ _ _ _ _ q723 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q725
                                                have q727 := Oom.fuse_neg _ _ _ _ _ _ q720 rfl rfl rfl false false q726
                                                have q728 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q716 q727)
                                                have q729 := Oom.fuse_pos _ _ _ _ _ _ q148 rfl rfl rfl true _ q713 q728
                                                have q730 := Oom.fuse_neg _ _ _ _ _ _ q140 rfl rfl rfl false false q729
                                                have q731 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999) (Int.ofNat 1)
                                                have q732 := Oom.fuse_left _ _ _ _ _ _ q731 q8 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                have q733 := Oom.fuse_left _ _ _ _ _ _ q732 q10 (Int.negSucc 10019) (Int.negSucc 10019) rfl
                                                have q734 := Oom.fuse_both _ _ _ _ _ _ q733 q12 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998999999999999999989) rfl
                                                have q735 := Oom.fuse_cancel _ _ _ _ _ _ q734 q14 (Int.negSucc 999999999999999998) (Int.ofNat 1) rfl
                                                have q736 := Oom.fuse_both _ _ _ _ _ _ q735 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q737 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999998999999999999999990) (Int.ofNat 1)
                                                have q738 := Oom.fuse_left _ _ _ _ _ _ q737 q8 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                have q739 := Oom.fuse_both _ _ _ _ _ _ q738 q10 (Int.negSucc 10019) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998999999999999999990000000000000010019) rfl
                                                have q740 := Oom.fuse_cancel _ _ _ _ _ _ q739 q12 (Int.negSucc 999999999999999998999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q741 := Oom.fuse_both _ _ _ _ _ _ q740 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q742 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999998999999999999999990000000000000010020) (Int.ofNat 1)
                                                have q743 := @Eq.refl ℤ (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995)
                                                have q744 := Oom.fuse_both _ _ _ _ _ _ q742 q8 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995) q743
                                                have q745 := Oom.fuse_cancel _ _ _ _ _ _ q744 q10 (Int.negSucc 999999999999999998999999999999999990000000000000010019) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q746 := Oom.fuse_both _ _ _ _ _ _ q745 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q747 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999998999999999999999990000000000000010019999999999999999996) (Int.ofNat 1)
                                                have q748 := @Eq.refl ℤ (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                have q749 := Oom.fuse_right _ _ _ _ _ _ q747 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                  (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q748
                                                have q750 := Oom.fuse_cancel _ _ _ _ _ _ q749 q8 (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q751 := Oom.fuse_both _ _ _ _ _ _ q750 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q752 := Oom.fuse_nil (Int.ofNat 1)
                                                  (Int.ofNat 999999999999999998999999999999999990000000000000010019999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  (Int.ofNat 999999999999999998999999999999999990000000000000010019999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                have q753 := Oom.fuse_cancel _ _ _ _ _ _ q752 (Oom.V c.M)
                                                  (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                  (Int.ofNat 0))
                                                have q754 := @Eq.refl ℤ (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                have q755 := Oom.fuse_both _ _ _ _ _ _ q753 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q754
                                                have q756 := Oom.fuse_pos _ _ _ _ _ _ q755 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q272
                                                have q757 := Oom.fuse_pos _ _ _ _ _ _ q751 rfl rfl rfl true _ q756 q361
                                                have q758 := Oom.fuse_pos _ _ _ _ _ _ q746 rfl rfl rfl true _ q757 q376
                                                have q759 := Oom.fuse_pos _ _ _ _ _ _ q741 rfl rfl rfl true _ q758 q436
                                                have q760 := Oom.fuse_pos _ _ _ _ _ _ q736 rfl rfl rfl true _ q759 q451
                                                have q761 := Oom.fuse_both _ _ _ _ _ _ q143 q14 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998) rfl
                                                have q762 := Oom.fuse_cancel _ _ _ _ _ _ q761 q16 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q763 := Oom.fuse_both _ _ _ _ _ _ q762 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q764 := Oom.fuse_pos _ _ _ _ _ _ q763 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q760 q466
                                                have q765 := Oom.fuse_cancel _ _ _ _ _ _ q136 q67 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q766 := Oom.fuse_both _ _ _ _ _ _ q765 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q767 := Oom.fuse_neg _ _ _ _ _ _ q766 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q764
                                                have q768 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q131 q730 q767)
                                                have q769 := Oom.fuse_pos _ _ _ _ _ _ q89 rfl rfl rfl true _ q123 q768
                                                have q770 := Oom.fuse_neg _ _ _ _ _ _ q81 rfl rfl rfl false false q769
                                                have q771 := Oom.fuse_left _ _ _ _ _ _ q44 q10 (Int.negSucc 10019) (Int.negSucc 10019) rfl
                                                have q772 := Oom.fuse_left _ _ _ _ _ _ q771 q12 (Int.ofNat 10) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
                                                have q773 := Oom.fuse_both _ _ _ _ _ _ q772 q14 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998) (@Eq.refl ℤ (Int.negSucc 999999999999999998))
                                                have q774 := Oom.fuse_cancel _ _ _ _ _ _ q773 q16 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q775 := Oom.fuse_both _ _ _ _ _ _ q774 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                                                have q776 := Oom.fuse_left _ _ _ _ _ _ q731 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q777 := Oom.fuse_left _ _ _ _ _ _ q776 q8 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                have q778 := Oom.fuse_left _ _ _ _ _ _ q777 q10 (Int.negSucc 10019) (Int.negSucc 10019) rfl
                                                have q779 := @Eq.refl ℤ (Int.negSucc 999999999999999998999999999999999989)
                                                have q780 := Oom.fuse_both _ _ _ _ _ _ q778 q12 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998999999999999999989) q779
                                                have q781 := Oom.fuse_cancel _ _ _ _ _ _ q780 q14 (Int.negSucc 999999999999999998) (Int.ofNat 1) rfl
                                                have q782 := Oom.fuse_both _ _ _ _ _ _ q781 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                                                have q783 := Oom.fuse_left _ _ _ _ _ _ q737 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q784 := Oom.fuse_left _ _ _ _ _ _ q783 q8 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                have q785 := Oom.fuse_both _ _ _ _ _ _ q784 q10 (Int.negSucc 10019) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998999999999999999990000000000000010019) rfl
                                                have q786 := Oom.fuse_cancel _ _ _ _ _ _ q785 q12 (Int.negSucc 999999999999999998999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q787 := Oom.fuse_both _ _ _ _ _ _ q786 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                                                have q788 := Oom.fuse_left _ _ _ _ _ _ q742 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q789 := Oom.fuse_both _ _ _ _ _ _ q788 q8 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995) q743
                                                have q790 := Oom.fuse_cancel _ _ _ _ _ _ q789 q10 (Int.negSucc 999999999999999998999999999999999990000000000000010019) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q791 := Oom.fuse_both _ _ _ _ _ _ q790 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                have q792 := Oom.fuse_nil (Int.ofNat 1)
                                                  (Int.ofNat 499999999999999999499999999999999995000000000000005009999999999999999998000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  (Int.ofNat 499999999999999999499999999999999995000000000000005009999999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                have q793 := Oom.fuse_cancel _ _ _ _ _ _ q792 (Oom.V c.M)
                                                  (Int.negSucc 499999999999999999499999999999999995000000000000005009999999999999999997999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                  (Int.ofNat 0))
                                                have q794 := @Eq.refl ℤ (Int.negSucc 499999999999999999499999999999999995000000000000005009999999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                have q795 := Oom.fuse_both _ _ _ _ _ _ q793 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q794
                                                have q796 := Oom.fuse_pos _ _ _ _ _ _ q795 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q272
                                                have q797 := Oom.fuse_left _ _ _ _ _ _ q102 (Oom.V c.M)
                                                  (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                  (Int.negSucc 499999999999999999499999999999999995000000000000005009999999999999999997999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                have q798 := Oom.fuse_cancel _ _ _ _ _ _ q797 q6 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q799 := Oom.fuse_both _ _ _ _ _ _ q798 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1))
                                                have q800 := Oom.fuse_pos _ _ _ _ _ _ q799 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q796 q115
                                                have q801 := Oom.fuse_left _ _ _ _ _ _ q749 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q802 := Oom.fuse_cancel _ _ _ _ _ _ q801 q8 (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q803 := Oom.fuse_both _ _ _ _ _ _ q802 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                have q804 := Oom.fuse_pos _ _ _ _ _ _ q803 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q800 q361
                                                have q805 := Oom.fuse_pos _ _ _ _ _ _ q791 rfl rfl rfl true _ q804 q376
                                                have q806 := Oom.fuse_pos _ _ _ _ _ _ q787 rfl rfl rfl true _ q805 q436
                                                have q807 := Oom.fuse_pos _ _ _ _ _ _ q782 rfl rfl rfl true _ q806 q451
                                                have q808 := Oom.fuse_pos _ _ _ _ _ _ q775 rfl rfl rfl true _ q807 q466
                                                have q809 := Oom.fuse_cancel _ _ _ _ _ _ q61 q62 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q810 := Oom.fuse_both _ _ _ _ _ _ q809 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                have q811 := Oom.fuse_neg _ _ _ _ _ _ q810 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q808
                                                have q812 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q72 q770 q811)
                                                have q813 := Oom.fuse_cancel _ _ _ _ _ _ q55 q62 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q814 := Oom.fuse_both _ _ _ _ _ _ q813 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q815 := Oom.fuse_pos _ _ _ _ _ _ q814 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q812
                                                have q816 := Oom.fuse_neg _ _ _ _ _ _ q65 rfl rfl rfl false false q815
                                                have q817 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q34 (Oom.dot (Int.ofNat 1) q62 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q2 _
                                                  (@Oom.eq_le q2 _ rfl)) q816
                                                have q818 := Oom.fuse_pos _ _ _ _ _ _ q57 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q817)
                                                have q819 := Oom.fuse_right _ _ _ _ _ _ q5 q10 (Int.negSucc 12) (Int.ofNat 13) rfl
                                                have q820 := Oom.fuse_right _ _ _ _ _ _ q819 q14 (Int.ofNat 2) (Int.negSucc 1) rfl
                                                let q821 := Oom.L (c.T ^ 2 / c.p ^ 13)
                                                have q822 := Oom.fuse_left _ _ _ _ _ _ q820 q821 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q823 := Oom.fuse_cancel _ _ _ _ _ _ q822 q33 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q824 := Oom.fuse_both _ _ _ _ _ _ q823 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q825 := Oom.fuse_cancel _ _ _ _ _ _ q22 q10 (Int.ofNat 13) (Int.negSucc 12) rfl
                                                have q826 := Oom.fuse_cancel _ _ _ _ _ _ q825 q14 (Int.negSucc 1) (Int.ofNat 2) rfl
                                                have q827 := Oom.fuse_cancel _ _ _ _ _ _ q826 q821 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q828 := Oom.fuse_both _ _ _ _ _ _ q827 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                let q830 := Oom.L (c.p ^ 13)
                                                let q831 := Oom.L (c.T ^ 2)
                                                let q833 := Oom.dot (Int.negSucc 0) q821 Oom.dotZ
                                                have q835 := fun (q829 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q821 (Oom.dot (Int.negSucc 0) q830 (Oom.dot (Int.ofNat 1) q831 Oom.dotZ)))))
                                                  (q832 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q833)) => And.left (@Oom.Laws.L_div_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q821 _ _ _
                                                  (@Oom.Order.step _ _ q831 q830 _ _ rfl) rfl) q829) q832
                                                have q836 := Oom.fuse_left _ _ _ _ _ _ q820 q831 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q837 := Oom.fuse_left _ _ _ _ _ _ q836 q830 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q838 := Oom.fuse_cancel _ _ _ _ _ _ q837 q821 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q839 := Oom.fuse_both _ _ _ _ _ _ q838 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q840 := Oom.fuse_left _ _ _ _ _ _ q825 q14 (Int.negSucc 1) (Int.negSucc 1) rfl
                                                have q841 := Oom.fuse_left _ _ _ _ _ _ q840 q831 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q842 := Oom.fuse_cancel _ _ _ _ _ _ q841 q830 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q843 := Oom.fuse_both _ _ _ _ _ _ q842 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q844 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.T ^ 2 :)) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                                                have q845 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                                have q846 := Oom.fuse_right _ _ _ _ _ _ q845 q14 (Int.ofNat 2) (Int.negSucc 0) rfl
                                                have q847 := Oom.fuse_left _ _ _ _ _ _ q846 q125 (Int.ofNat 2) (Int.ofNat 1) rfl
                                                have q848 := Oom.fuse_cancel _ _ _ _ _ _ q847 q831 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q849 := Oom.fuse_both _ _ _ _ _ _ q848 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q850 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
                                                have q851 := Oom.fuse_right _ _ _ _ _ _ q5 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q852 := Oom.fuse_left _ _ _ _ _ _ q851 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q853 := Oom.fuse_cancel _ _ _ _ _ _ q852 q125 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q854 := Oom.fuse_both _ _ _ _ _ _ q853 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q855 := Oom.fuse_cancel _ _ _ _ _ _ q22 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q856 := Oom.fuse_cancel _ _ _ _ _ _ q855 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q857 := Oom.fuse_both _ _ _ _ _ _ q856 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q858 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                                                have q859 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.ofNat 1) q14 Oom.dotZ)) :) q858
                                                have q860 := Oom.fuse_pos _ _ _ _ _ _ q857 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q859
                                                have q861 := Oom.fuse_neg _ _ _ _ _ _ q854 rfl rfl rfl false false q860
                                                have q862 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q125 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :) _ q850 q861
                                                have q863 := Oom.fuse_cancel _ _ _ _ _ _ q855 q125 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q864 := Oom.fuse_both _ _ _ _ _ _ q863 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q865 := Oom.fuse_pos _ _ _ _ _ _ q864 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q862)
                                                have q866 := Oom.fuse_neg _ _ _ _ _ _ q849 rfl rfl rfl false false q865
                                                have q867 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
                                                have q868 := Oom.fuse_right _ _ _ _ _ _ q867 q12 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999) rfl
                                                have q869 := Oom.fuse_cancel _ _ _ _ _ _ q868 q14 (Int.negSucc 1) (Int.ofNat 1) rfl
                                                have q870 := Oom.fuse_both _ _ _ _ _ _ q869 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q871 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000) (Int.ofNat 1)
                                                have q872 := Oom.fuse_right _ _ _ _ _ _ q871 q10 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999999999999999999999) rfl
                                                have q873 := Oom.fuse_cancel _ _ _ _ _ _ q872 q12 (Int.negSucc 1999999999999999999) (Int.ofNat 1) rfl
                                                have q874 := Oom.fuse_both _ _ _ _ _ _ q873 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q875 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000) (Int.ofNat 1)
                                                have q876 := Oom.fuse_right _ _ _ _ _ _ q875 q8 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999999999999999999999999999999999999999) rfl
                                                have q877 := Oom.fuse_cancel _ _ _ _ _ _ q876 q10 (Int.negSucc 1999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q878 := Oom.fuse_both _ _ _ _ _ _ q877 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q879 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                have q880 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                have q881 := Oom.fuse_right _ _ _ _ _ _ q879 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                  (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q880
                                                have q882 := Oom.fuse_cancel _ _ _ _ _ _ q881 q8 (Int.negSucc 1999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q883 := Oom.fuse_both _ _ _ _ _ _ q882 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q884 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                have q885 := Oom.fuse_cancel _ _ _ _ _ _ q884 (Oom.V c.M)
                                                  (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q886 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                have q887 := Oom.fuse_both _ _ _ _ _ _ q885 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q886
                                                have q888 := Oom.fuse_pos _ _ _ _ _ _ q887 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q272
                                                have q889 := Oom.fuse_pos _ _ _ _ _ _ q883 rfl rfl rfl true _ q888 q361
                                                have q890 := Oom.fuse_pos _ _ _ _ _ _ q878 rfl rfl rfl true _ q889 q376
                                                have q891 := Oom.fuse_pos _ _ _ _ _ _ q874 rfl rfl rfl true _ q890 q436
                                                have q892 := Oom.fuse_pos _ _ _ _ _ _ q870 rfl rfl rfl true _ q891 q451
                                                have q893 := Oom.fuse_right _ _ _ _ _ _ q5 q14 (Int.ofNat 2) (Int.negSucc 1) rfl
                                                have q894 := Oom.fuse_cancel _ _ _ _ _ _ q893 q831 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q895 := Oom.fuse_both _ _ _ _ _ _ q894 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q896 := Oom.fuse_neg _ _ _ _ _ _ q895 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q892
                                                let q897 := Oom.dot (Int.negSucc 0) q831 Oom.dotZ
                                                have q898 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q831 (Oom.dot (Int.ofNat 2) q125 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU q897)) _ q844 q866 q896
                                                have q899 := Oom.fuse_cancel _ _ _ _ _ _ q22 q14 (Int.negSucc 1) (Int.ofNat 2) rfl
                                                have q900 := Oom.fuse_cancel _ _ _ _ _ _ q899 q831 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q901 := Oom.fuse_both _ _ _ _ _ _ q900 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q902 := Oom.fuse_pos _ _ _ _ _ _ q901 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q898)
                                                have q903 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ 13 :)) _ (@Eq.refl ℕ 13) (@Eq.refl Bool true)
                                                have q904 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 13)
                                                have q905 := Oom.fuse_right _ _ _ _ _ _ q904 q10 (Int.negSucc 12) (Int.ofNat 1) rfl
                                                have q906 := Oom.fuse_left _ _ _ _ _ _ q905 q230 (Int.negSucc 12) (Int.negSucc 0) rfl
                                                have q907 := Oom.fuse_cancel _ _ _ _ _ _ q906 q830 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q908 := Oom.fuse_both _ _ _ _ _ _ q907 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q909 := Oom.fuse_neg _ _ _ _ _ _ q908 rfl rfl rfl false false q663
                                                have q910 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q830 (Oom.dot (Int.negSucc 12) q230 Oom.dotZ)))) _ q903 q909
                                                have q911 := Oom.fuse_pos _ _ _ _ _ _ q843 rfl rfl rfl true _ q902 (Oom.FM.Forward.toHolds _ _ q910)
                                                have q912 := Oom.fuse_neg _ _ _ _ _ _ q839 rfl rfl rfl false false q911
                                                have q913 := Oom.fuse_left _ _ _ _ _ _ q867 q10 (Int.ofNat 13) (Int.ofNat 13) rfl
                                                have q914 := Oom.fuse_right _ _ _ _ _ _ q913 q12 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999) rfl
                                                have q915 := Oom.fuse_cancel _ _ _ _ _ _ q914 q14 (Int.negSucc 1) (Int.ofNat 1) rfl
                                                have q916 := Oom.fuse_both _ _ _ _ _ _ q915 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q917 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999999999999999999999999999999999987) (Int.ofNat 1)
                                                have q918 := Oom.fuse_right _ _ _ _ _ _ q917 q8 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999999999999999999986999999999999999999) rfl
                                                have q919 := Oom.fuse_cancel _ _ _ _ _ _ q918 q10 (Int.negSucc 1999999999999999999999999999999999986) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q920 := Oom.fuse_both _ _ _ _ _ _ q919 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q921 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999999999999999999999999999999999987000000000000000000) (Int.ofNat 1)
                                                have q922 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999986999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                have q923 := Oom.fuse_right _ _ _ _ _ _ q921 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                  (Int.negSucc 1999999999999999999999999999999999986999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q922
                                                have q924 := Oom.fuse_cancel _ _ _ _ _ _ q923 q8 (Int.negSucc 1999999999999999999999999999999999986999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q925 := Oom.fuse_both _ _ _ _ _ _ q924 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q926 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999999999999999999999999999999999987000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  (Int.ofNat 1999999999999999999999999999999999987000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                have q927 := Oom.fuse_cancel _ _ _ _ _ _ q926 (Oom.V c.M)
                                                  (Int.negSucc 1999999999999999999999999999999999986999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q928 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999987000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                have q929 := Oom.fuse_both _ _ _ _ _ _ q927 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q928
                                                have q930 := Oom.fuse_pos _ _ _ _ _ _ q929 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q272
                                                have q931 := Oom.fuse_pos _ _ _ _ _ _ q925 rfl rfl rfl true _ q930 q361
                                                have q932 := Oom.fuse_pos _ _ _ _ _ _ q920 rfl rfl rfl true _ q931 q376
                                                have q933 := Oom.fuse_both _ _ _ _ _ _ q871 q10 (Int.ofNat 13) (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999999999999999999986) rfl
                                                have q934 := Oom.fuse_cancel _ _ _ _ _ _ q933 q12 (Int.negSucc 1999999999999999999) (Int.ofNat 1) rfl
                                                have q935 := Oom.fuse_both _ _ _ _ _ _ q934 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q936 := Oom.fuse_pos _ _ _ _ _ _ q935 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q932 q436
                                                have q937 := Oom.fuse_pos _ _ _ _ _ _ q916 rfl rfl rfl true _ q936 q451
                                                have q938 := Oom.fuse_cancel _ _ _ _ _ _ q820 q821 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q939 := Oom.fuse_both _ _ _ _ _ _ q938 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q940 := Oom.fuse_neg _ _ _ _ _ _ q939 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q937
                                                have q941 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q835 q912 q940)
                                                have q942 := Oom.fuse_pos _ _ _ _ _ _ q828 rfl rfl rfl true _ Oom.miss_zero q941
                                                have q943 := Oom.fuse_neg _ _ _ _ _ _ q824 rfl rfl rfl false false q942
                                                have q944 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q33 (Oom.dot (Int.ofNat 1) q821 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q3 _
                                                  (@Oom.eq_le q3 _ rfl)) q943
                                                have q945 := Oom.fuse_pos _ _ _ _ _ _ q51 rfl rfl rfl true _ q818 (Oom.FM.Forward.toHolds _ _ q944)
                                                have q946 := Oom.fuse_neg _ _ _ _ _ _ q42 rfl rfl rfl false false q945
                                                have q947 := Oom.fuse_left _ _ _ _ _ _ q44 q10 (Int.negSucc 10006) (Int.negSucc 10006) rfl
                                                have q948 := Oom.fuse_left _ _ _ _ _ _ q947 q12 (Int.ofNat 10) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
                                                have q949 := Oom.fuse_both _ _ _ _ _ _ q948 q14 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                                                have q950 := Oom.fuse_cancel _ _ _ _ _ _ q949 q16 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q951 := Oom.fuse_both _ _ _ _ _ _ q950 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                                                have q952 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
                                                have q953 := Oom.fuse_left _ _ _ _ _ _ q952 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q954 := Oom.fuse_left _ _ _ _ _ _ q953 q8 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                have q955 := Oom.fuse_left _ _ _ _ _ _ q954 q10 (Int.negSucc 10006) (Int.negSucc 10006) rfl
                                                have q956 := Oom.fuse_both _ _ _ _ _ _ q955 q12 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
                                                have q957 := Oom.fuse_cancel _ _ _ _ _ _ q956 q14 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
                                                have q958 := Oom.fuse_both _ _ _ _ _ _ q957 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                                                have q959 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990) (Int.ofNat 1)
                                                have q960 := Oom.fuse_left _ _ _ _ _ _ q959 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q961 := Oom.fuse_left _ _ _ _ _ _ q960 q8 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                have q962 := Oom.fuse_both _ _ _ _ _ _ q961 q10 (Int.negSucc 10006) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000010006) rfl
                                                have q963 := Oom.fuse_cancel _ _ _ _ _ _ q962 q12 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) rfl
                                                have q964 := Oom.fuse_both _ _ _ _ _ _ q963 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                                                have q965 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010007) (Int.ofNat 1)
                                                have q966 := Oom.fuse_left _ _ _ _ _ _ q965 q6 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q967 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010006999999999999999995)
                                                have q968 := Oom.fuse_both _ _ _ _ _ _ q966 q8 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999990000000000000010006999999999999999995) q967
                                                have q969 := Oom.fuse_cancel _ _ _ _ _ _ q968 q10 (Int.negSucc 1000000000000000000999999999999999990000000000000010006) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q970 := Oom.fuse_both _ _ _ _ _ _ q969 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                                                have q971 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000010006999999999999999996) (Int.ofNat 1)
                                                have q972 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000010006999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                have q973 := Oom.fuse_right _ _ _ _ _ _ q971 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                  (Int.negSucc 1000000000000000000999999999999999990000000000000010006999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q972
                                                have q974 := Oom.fuse_left _ _ _ _ _ _ q973 q6 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q975 := Oom.fuse_cancel _ _ _ _ _ _ q974 q8 (Int.negSucc 1000000000000000000999999999999999990000000000000010006999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q976 := Oom.fuse_both _ _ _ _ _ _ q975 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                                                have q977 := Oom.fuse_nil (Int.ofNat 1)
                                                  (Int.ofNat 500000000000000000499999999999999995000000000000005003499999999999999998000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  (Int.ofNat 500000000000000000499999999999999995000000000000005003499999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                have q978 := Oom.fuse_cancel _ _ _ _ _ _ q977 (Oom.V c.M)
                                                  (Int.negSucc 500000000000000000499999999999999995000000000000005003499999999999999997999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                  (Int.ofNat 0))
                                                have q979 := @Eq.refl ℤ (Int.negSucc 500000000000000000499999999999999995000000000000005003499999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                have q980 := Oom.fuse_both _ _ _ _ _ _ q978 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q979
                                                have q981 := Oom.fuse_pos _ _ _ _ _ _ q980 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q272
                                                have q982 := Oom.fuse_left _ _ _ _ _ _ q102 (Oom.V c.M)
                                                  (Int.negSucc 1000000000000000000999999999999999990000000000000010006999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                                  (Int.negSucc 500000000000000000499999999999999995000000000000005003499999999999999997999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                have q983 := Oom.fuse_cancel _ _ _ _ _ _ q982 q6 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q984 := Oom.fuse_both _ _ _ _ _ _ q983 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1))
                                                have q985 := Oom.fuse_pos _ _ _ _ _ _ q984 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q981 q115
                                                have q986 := Oom.fuse_pos _ _ _ _ _ _ q976 rfl rfl rfl true _ q985 q361
                                                have q987 := Oom.fuse_pos _ _ _ _ _ _ q970 rfl rfl rfl true _ q986 q376
                                                have q988 := Oom.fuse_pos _ _ _ _ _ _ q964 rfl rfl rfl true _ q987 q436
                                                have q989 := Oom.fuse_pos _ _ _ _ _ _ q958 rfl rfl rfl true _ q988 q451
                                                have q990 := Oom.fuse_pos _ _ _ _ _ _ q951 rfl rfl rfl true _ q989 q466
                                                have q991 := Oom.fuse_cancel _ _ _ _ _ _ q17 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q992 := Oom.fuse_both _ _ _ _ _ _ q991 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                have q993 := Oom.fuse_neg _ _ _ _ _ _ q992 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q990
                                                have q994 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q38 q946 q993)
                                                have q995 := Oom.fuse_cancel _ _ _ _ _ _ q28 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q996 := Oom.fuse_both _ _ _ _ _ _ q995 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q997 := Oom.fuse_pos _ _ _ _ _ _ q996 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q994
                                                have q998 := Oom.fuse_left _ _ _ _ _ _ q17 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q999 := Oom.fuse_cancel _ _ _ _ _ _ q998 (Oom.L (Nat.card B)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1000 := Oom.fuse_both _ _ _ _ _ _ q999 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1001 := Oom.fuse_neg _ _ _ _ _ _ q1000 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q997
                                                have q1002 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card B)) (Oom.dot (Int.ofNat 1) q32 Oom.dotZ)))) _
                                                  (Oom.Laws.L_leRow _ _ small) q1001
                                                have q1003 := Oom.fuse_pos _ _ _ _ _ _ q30 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1002)
                                                have q1004 := Oom.fuse_neg _ _ _ _ _ _ q21 rfl rfl rfl false false q1003
                                                have q1005 := Oom.fuse_cancel _ _ _ _ _ _ q22 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1006 := Oom.fuse_cancel _ _ _ _ _ _ q1005 q8 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                have q1007 := Oom.fuse_cancel _ _ _ _ _ _ q1006 q10 (Int.ofNat 10007) (Int.negSucc 10006) rfl
                                                have q1008 := Oom.fuse_cancel _ _ _ _ _ _ q1007 q12 (Int.negSucc 9) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1009 := Oom.fuse_cancel _ _ _ _ _ _ q1008 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1010 := Oom.fuse_cancel _ _ _ _ _ _ q1009 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1011 := Oom.fuse_cancel _ _ _ _ _ _ q1010 q19 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1012 := Oom.fuse_both _ _ _ _ _ _ q1011 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                let q1014 := Oom.L (Fintype.card (Fin q2 × Fin q3))
                                                have q1017 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1018 := Oom.fuse_right _ _ _ _ _ _ q1017 q8 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                have q1019 := Oom.fuse_right _ _ _ _ _ _ q1018 q10 (Int.negSucc 10006) (Int.ofNat 10007) rfl
                                                have q1020 := Oom.fuse_right _ _ _ _ _ _ q1019 q12 (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                                                have q1021 := Oom.fuse_right _ _ _ _ _ _ q1020 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1022 := Oom.fuse_right _ _ _ _ _ _ q1021 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1023 := Oom.fuse_left _ _ _ _ _ _ q1022 q1014 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1024 := Oom.fuse_cancel _ _ _ _ _ _ q1023 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1025 := Oom.fuse_both _ _ _ _ _ _ q1024 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1028 := fun (q1026 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1014 (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin q2 × Fin q3))) Oom.dotZ)))) =>
                                                  Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@Oom.fcard _ _))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q1014 _ _ rfl) q1026)
                                                let q1030 := Oom.L (Nat.card (Fin q2) * Nat.card (Fin q3))
                                                have q1032 := fun (q1029 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Fin q2 × Fin q3))) (Oom.dot (Int.negSucc 0) q1030 Oom.dotZ)))) =>
                                                  Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@Nat.card_prod _ _))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1030 _ _ _ rfl) q1029)
                                                let q1034 := Oom.L (Nat.card (Fin q3))
                                                let q1035 := Oom.L (Nat.card (Fin q2))
                                                let q1036 := Oom.dot (Int.negSucc 0) q1035 Oom.dotZ
                                                have q1040 := fun (q1033 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1030 (Oom.dot (Int.negSucc 0) q1034 q1036)))) (q1037 : Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU q1036)) (q1038 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1034 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1030 _ _ _ (@Oom.Order.step _ _ q1035 q1034 _ q1036 rfl) rfl) q1033) q1037 q1038
                                                have q1041 := Oom.fuse_left _ _ _ _ _ _ q1022 q1035 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1042 := Oom.fuse_left _ _ _ _ _ _ q1041 q1034 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1043 := Oom.fuse_cancel _ _ _ _ _ _ q1042 q1030 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1044 := Oom.fuse_both _ _ _ _ _ _ q1043 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1045 := Oom.fuse_left _ _ _ _ _ _ q22 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1046 := Oom.fuse_left _ _ _ _ _ _ q1045 q8 (Int.negSucc 3) (Int.negSucc 3) rfl
                                                have q1047 := Oom.fuse_both _ _ _ _ _ _ q1046 q10 (Int.ofNat 10007) (Int.ofNat 13) (Int.ofNat 10020) rfl
                                                have q1048 := Oom.fuse_left _ _ _ _ _ _ q1047 q12 (Int.negSucc 9) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                                                have q1049 := Oom.fuse_both _ _ _ _ _ _ q1048 q14 (Int.ofNat 1) (Int.negSucc 1) (Int.negSucc 0) rfl
                                                have q1050 := Oom.fuse_left _ _ _ _ _ _ q1049 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1051 := Oom.fuse_left _ _ _ _ _ _ q1050 q1035 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1052 := Oom.fuse_cancel _ _ _ _ _ _ q1051 q1034 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1053 := Oom.fuse_both _ _ _ _ _ _ q1052 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                have q1054 := Oom.fuse_cancel _ _ _ _ _ _ q1006 q10 (Int.ofNat 10020) (Int.negSucc 10019) rfl
                                                have q1055 := Oom.fuse_cancel _ _ _ _ _ _ q1054 q12 (Int.negSucc 9) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1056 := Oom.fuse_cancel _ _ _ _ _ _ q1055 q14 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1057 := Oom.fuse_cancel _ _ _ _ _ _ q1056 q16 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1058 := Oom.fuse_cancel _ _ _ _ _ _ q1057 q1035 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1059 := Oom.fuse_both _ _ _ _ _ _ q1058 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                have q1062 := fun (q1060 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1035 (Oom.dot (Int.negSucc 0) q34 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                  (Oom.eq_bwd _ _ (Nat.card_fin q2))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q34 q1035 _ _ rfl) q1060)
                                                have q1063 := Oom.fuse_right _ _ _ _ _ _ q1018 q10 (Int.negSucc 10019) (Int.ofNat 10020) rfl
                                                have q1064 := Oom.fuse_right _ _ _ _ _ _ q1063 q12 (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                                                have q1065 := Oom.fuse_right _ _ _ _ _ _ q1064 q14 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1066 := Oom.fuse_right _ _ _ _ _ _ q1065 q16 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1067 := Oom.fuse_left _ _ _ _ _ _ q1066 q34 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1068 := Oom.fuse_cancel _ _ _ _ _ _ q1067 q1035 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1069 := Oom.fuse_both _ _ _ _ _ _ q1068 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1072 := fun (q1070 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q34 q70))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ q2 rfl) (@Oom.Order.restore _ _ _ _
                                                  (@Oom.Order.step _ _ q62 q34 _ q70 rfl) q1070)
                                                have q1077 := fun (q1073 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q62 (Oom.dot (Int.negSucc 0) q67 q92)))) (q1074 : Oom.Miss false q93)
                                                  (q1075 : Oom.Miss false q128) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q62 _ _ _ (@Oom.Order.step _ _ q68 q67 _ q92 rfl) rfl) q1073) q1074 q1075
                                                have q1078 := Oom.fuse_left _ _ _ _ _ _ q1017 q68 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1079 := Oom.fuse_right _ _ _ _ _ _ q1078 q8 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                have q1080 := Oom.fuse_right _ _ _ _ _ _ q1079 q10 (Int.negSucc 10019) (Int.ofNat 10020) (@Eq.refl ℤ (Int.ofNat 10020))
                                                have q1081 := Oom.fuse_right _ _ _ _ _ _ q1080 q12 (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                                                have q1082 := Oom.fuse_right _ _ _ _ _ _ q1081 q14 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1083 := Oom.fuse_right _ _ _ _ _ _ q1082 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1084 := Oom.fuse_left _ _ _ _ _ _ q1083 q67 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1085 := Oom.fuse_cancel _ _ _ _ _ _ q1084 q62 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1086 := Oom.fuse_both _ _ _ _ _ _ q1085 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1087 := Oom.fuse_left _ _ _ _ _ _ q1045 q68 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1088 := Oom.fuse_cancel _ _ _ _ _ _ q1087 q8 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                have q1089 := Oom.fuse_cancel _ _ _ _ _ _ q1088 q10 (Int.ofNat 10020) (Int.negSucc 10019) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1090 := Oom.fuse_cancel _ _ _ _ _ _ q1089 q12 (Int.negSucc 9) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1091 := Oom.fuse_cancel _ _ _ _ _ _ q1090 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1092 := Oom.fuse_cancel _ _ _ _ _ _ q1091 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1093 := Oom.fuse_cancel _ _ _ _ _ _ q1092 q67 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1094 := Oom.fuse_both _ _ _ _ _ _ q1093 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                let q1098 := Oom.dot (Int.negSucc 0) q6 Oom.dotZ
                                                have q1100 := fun (q1095 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q68 (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)))))
                                                  (q1096 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) (q1097 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1098)) =>
                                                  Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q68 _ _ _ (@Oom.Order.step _ _ _ q6 _ _ rfl) rfl) q1095) q1096 q1097
                                                have q1101 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L 2) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1102 := Oom.fuse_cancel _ _ _ _ _ _ q1101 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1103 := Oom.fuse_cancel _ _ _ _ _ _ q1102 q68 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1104 := Oom.fuse_both _ _ _ _ _ _ q1103 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1105 := Oom.fuse_neg _ _ _ _ _ _ q1104 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q22 _ _ _ (@Eq.refl ℤ
                                                  (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2
                                                  (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true))))
                                                have q1106 := Oom.fuse_cancel _ _ _ _ _ _ q102 (Oom.L 2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1107 := Oom.fuse_both _ _ _ _ _ _ q1106 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1108 := Oom.fuse_pos _ _ _ _ _ _ q1107 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 2 (@Eq.refl ℕ 2) 1
                                                  (@Eq.refl Bool true)))
                                                have q1109 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q68 q1098))) _ q1108
                                                have q1110 := Oom.FM.Forward.lift3 _ _ _ _ q1100 q1105 q1109 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q1098 _ _ q23 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0)))
                                                  (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q115))
                                                have q1111 := Oom.fuse_cancel _ _ _ _ _ _ q1005 q68 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1112 := Oom.fuse_both _ _ _ _ _ _ q1111 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                have q1113 := Oom.fuse_pos _ _ _ _ _ _ q1112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1110)
                                                have q1116 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q562)
                                                have q1117 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q560)
                                                have q1118 := Binary.div (Binary.mul (Binary.pow c.h q560) q1116) (Binary.pow 4 q1117)
                                                have q1119 := Oom.binary_eq _ _ (Scale.q_eq c) (Binary.div q561 (Binary.pow 20 q562))
                                                have q1120 := Binary.div (Oom.binary_eq _ _ (Scale.P_eq c) q1118) q1119
                                                have q1121 := Oom.binary_eq _ _ (Scale.T_eq c) (Binary.pow c.dT q560)
                                                have q1123 := fun (q1114 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q67 (Oom.dot (Int.ofNat 1) q125 q159)))) (q1115 : Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q125 Oom.dotZ))) => Oom.Laws.L_div_exact _ _ _ rfl q1120 q1121 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q67 _ _ _
                                                  (@Oom.Order.step _ _ q126 q125 _ q159 rfl) rfl) q1114) q1115
                                                have q1124 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                have q1125 := Oom.fuse_right _ _ _ _ _ _ q1124 q10 (Int.negSucc 10019) (Int.ofNat 10020) rfl
                                                have q1126 := Oom.fuse_right _ _ _ _ _ _ q1125 q12 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                have q1127 := Oom.fuse_right _ _ _ _ _ _ q1126 q14 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1128 := Oom.fuse_right _ _ _ _ _ _ q1127 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1129 := Oom.fuse_left _ _ _ _ _ _ q1128 q126 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1130 := Oom.fuse_left _ _ _ _ _ _ q1129 q125 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1131 := Oom.fuse_cancel _ _ _ _ _ _ q1130 q67 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1132 := Oom.fuse_both _ _ _ _ _ _ q1131 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q1133 := Oom.fuse_left _ _ _ _ _ _ q22 q8 (Int.negSucc 3) (Int.negSucc 3) rfl
                                                have q1134 := Oom.fuse_left _ _ _ _ _ _ q1133 q10 (Int.ofNat 10020) (Int.ofNat 10020) rfl
                                                have q1135 := Oom.fuse_left _ _ _ _ _ _ q1134 q12 (Int.negSucc 9) (Int.negSucc 9) rfl
                                                have q1136 := Oom.fuse_cancel _ _ _ _ _ _ q1135 q14 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1137 := Oom.fuse_left _ _ _ _ _ _ q1136 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1138 := Oom.fuse_left _ _ _ _ _ _ q1137 q126 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1139 := Oom.fuse_cancel _ _ _ _ _ _ q1138 q125 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1140 := Oom.fuse_both _ _ _ _ _ _ q1139 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q1141 := Oom.fuse_cancel _ _ _ _ _ _ q22 q8 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                have q1142 := Oom.fuse_cancel _ _ _ _ _ _ q1141 q10 (Int.ofNat 10020) (Int.negSucc 10019) rfl
                                                have q1143 := Oom.fuse_cancel _ _ _ _ _ _ q1142 q12 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                have q1144 := Oom.fuse_cancel _ _ _ _ _ _ q1143 q16 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1145 := Oom.fuse_cancel _ _ _ _ _ _ q1144 q126 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1146 := Oom.fuse_both _ _ _ _ _ _ q1145 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q1150 := fun (q1147 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q126 (Oom.dot (Int.ofNat 1) q156 (Oom.dot (Int.negSucc 0) q157 Oom.dotZ)))))
                                                  (q1148 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q156 Oom.dotZ))) => Oom.Laws.L_div_exact _ _ _ rfl (Oom.binary_eq _ _ (Scale.P_eq c) q1118) q1119
                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q126 _ _ _ (@Oom.Order.step _ _ q157 q156 _ _ rfl) rfl) q1147) q1148
                                                have q1151 := Oom.fuse_right _ _ _ _ _ _ q1126 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1152 := Oom.fuse_left _ _ _ _ _ _ q1151 q157 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1153 := Oom.fuse_left _ _ _ _ _ _ q1152 q156 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1154 := Oom.fuse_cancel _ _ _ _ _ _ q1153 q126 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1155 := Oom.fuse_both _ _ _ _ _ _ q1154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q1156 := Oom.fuse_both _ _ _ _ _ _ q1133 q10 (Int.ofNat 10020) (Int.negSucc 19) (Int.ofNat 10000) rfl
                                                have q1157 := Oom.fuse_cancel _ _ _ _ _ _ q1156 q12 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                have q1158 := Oom.fuse_left _ _ _ _ _ _ q1157 q16 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1159 := Oom.fuse_left _ _ _ _ _ _ q1158 q157 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1160 := Oom.fuse_cancel _ _ _ _ _ _ q1159 q156 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1161 := Oom.fuse_both _ _ _ _ _ _ q1160 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q1162 := Oom.fuse_cancel _ _ _ _ _ _ q1141 q10 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                have q1163 := Oom.fuse_cancel _ _ _ _ _ _ q1162 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1164 := Oom.fuse_cancel _ _ _ _ _ _ q1163 q157 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1165 := Oom.fuse_both _ _ _ _ _ _ q1164 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1168 := fun (q1166 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q157 q188))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (Scale.P_eq c)))
                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q178 q157 _ q188 rfl) q1166)
                                                have q1169 := Oom.fuse_right _ _ _ _ _ _ q1124 q10 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                have q1170 := Oom.fuse_right _ _ _ _ _ _ q1169 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1171 := Oom.fuse_left _ _ _ _ _ _ q1170 q178 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1172 := Oom.fuse_cancel _ _ _ _ _ _ q1171 q157 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1173 := Oom.fuse_both _ _ _ _ _ _ q1172 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                let q1176 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q185 Oom.dotZ)
                                                have q1178 := fun (q1174 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q178 (Oom.dot (Int.ofNat 1) q185 q207)))) (q1175 : Oom.Miss false q1176) =>
                                                  Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul (Binary.pow c.h q560) q1116) (Binary.pow 4 q1117) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q178 _ _ _
                                                  (@Oom.Order.step _ _ q186 q185 _ q207 rfl) rfl) q1174) q1175
                                                have q1179 := Oom.fuse_left _ _ _ _ _ _ q1170 q186 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1180 := Oom.fuse_left _ _ _ _ _ _ q1179 q185 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1181 := Oom.fuse_cancel _ _ _ _ _ _ q1180 q178 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1182 := Oom.fuse_both _ _ _ _ _ _ q1181 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1183 := Oom.fuse_left _ _ _ _ _ _ q1141 q10 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                                                have q1184 := Oom.fuse_left _ _ _ _ _ _ q1183 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1185 := Oom.fuse_left _ _ _ _ _ _ q1184 q186 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1186 := Oom.fuse_cancel _ _ _ _ _ _ q1185 q185 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1187 := Oom.fuse_both _ _ _ _ _ _ q1186 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q1188 := Oom.fuse_cancel _ _ _ _ _ _ q22 q10 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                have q1189 := Oom.fuse_cancel _ _ _ _ _ _ q1188 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1190 := Oom.fuse_cancel _ _ _ _ _ _ q1189 q186 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1191 := Oom.fuse_both _ _ _ _ _ _ q1190 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                let q1193 := Oom.dot (Int.negSucc 0) (Oom.L q177) Oom.dotZ
                                                have q1197 := fun (q1192 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q186 (Oom.dot (Int.negSucc 0) q205 q1193)))) (q1194 : Oom.Miss false (Oom.dot
                                                  (Int.negSucc 0) Oom.dotU q1193)) (q1195 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q205 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q186 _ _ _ (@Oom.Order.step _ _ _ q205 _ q1193 rfl) rfl) q1192) q1194 q1195
                                                have q1198 := Oom.fuse_right _ _ _ _ _ _ q5 q10 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                have q1199 := Oom.fuse_right _ _ _ _ _ _ q1198 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1200 := Oom.fuse_left _ _ _ _ _ _ q1199 (Oom.L q177) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1201 := Oom.fuse_left _ _ _ _ _ _ q1200 q205 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1202 := Oom.fuse_cancel _ _ _ _ _ _ q1201 q186 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1203 := Oom.fuse_both _ _ _ _ _ _ q1202 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q1204 := Oom.fuse_left _ _ _ _ _ _ q1188 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1205 := Oom.fuse_left _ _ _ _ _ _ q1204 (Oom.L q177) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1206 := Oom.fuse_cancel _ _ _ _ _ _ q1205 q205 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1207 := Oom.fuse_both _ _ _ _ _ _ q1206 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1208 := Oom.fuse_cancel _ _ _ _ _ _ q22 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1209 := Oom.fuse_cancel _ _ _ _ _ _ q1208 (Oom.L q177) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1210 := Oom.fuse_both _ _ _ _ _ _ q1209 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q1211 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q177) (Oom.dot (Int.negSucc 0) q16 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q177))
                                                have q1212 := Oom.fuse_pos _ _ _ _ _ _ q1210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1211
                                                have q1215 := fun (q1213 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q205 q381))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.h_eq c)))
                                                  (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q232 q205 _ q381 rfl) q1213)
                                                have q1216 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                                have q1217 := Oom.fuse_right _ _ _ _ _ _ q228 q10 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                                have q1218 := Oom.fuse_left _ _ _ _ _ _ q1217 q230 (Int.negSucc 9999) (Int.negSucc 0) rfl
                                                have q1219 := Oom.fuse_cancel _ _ _ _ _ _ q1218 q232 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1220 := Oom.fuse_both _ _ _ _ _ _ q1219 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1221 := Oom.fuse_neg _ _ _ _ _ _ q1220 rfl rfl rfl false false q663
                                                have q1222 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q232 (Oom.dot (Int.negSucc 9999) q230 Oom.dotZ)))) _ q1216 q1221
                                                have q1223 := Oom.fuse_cancel _ _ _ _ _ _ q1188 q232 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1224 := Oom.fuse_both _ _ _ _ _ _ q1223 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q1225 := Oom.fuse_pos _ _ _ _ _ _ q1224 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1222)
                                                have q1226 := Oom.fuse_left _ _ _ _ _ _ q1198 q232 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1227 := Oom.fuse_cancel _ _ _ _ _ _ q1226 q205 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1228 := Oom.fuse_both _ _ _ _ _ _ q1227 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1229 := Oom.fuse_neg _ _ _ _ _ _ q1228 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1225
                                                have q1230 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1215 q1229)
                                                have q1231 := Oom.fuse_pos _ _ _ _ _ _ q1207 rfl rfl rfl true _ q1212 q1230
                                                have q1232 := Oom.fuse_neg _ _ _ _ _ _ q1203 rfl rfl rfl false false q1231
                                                have q1233 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                have q1234 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                have q1235 := Oom.fuse_right _ _ _ _ _ _ q1233 q8 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q1234
                                                have q1236 := Oom.fuse_cancel _ _ _ _ _ _ q1235 q10 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1237 := Oom.fuse_both _ _ _ _ _ _ q1236 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1238 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                have q1239 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                have q1240 := Oom.fuse_right _ _ _ _ _ _ q1238 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                  (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q1239
                                                have q1241 := Oom.fuse_cancel _ _ _ _ _ _ q1240 q8 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1242 := Oom.fuse_both _ _ _ _ _ _ q1241 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1243 := Oom.fuse_nil (Int.ofNat 1)
                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                have q1244 := Oom.fuse_cancel _ _ _ _ _ _ q1243 (Oom.V c.M)
                                                  (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                  (Int.ofNat 0))
                                                have q1245 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                have q1246 := Oom.fuse_both _ _ _ _ _ _ q1244 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1245
                                                have q1247 := Oom.fuse_pos _ _ _ _ _ _ q1246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q272
                                                have q1248 := Oom.fuse_pos _ _ _ _ _ _ q1242 rfl rfl rfl false _ q1247 q361
                                                have q1249 := Oom.fuse_pos _ _ _ _ _ _ q1237 rfl rfl rfl false _ q1248 q376
                                                have q1250 := Oom.fuse_right _ _ _ _ _ _ q402 q10 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                have q1251 := Oom.fuse_cancel _ _ _ _ _ _ q1250 q12 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1252 := Oom.fuse_both _ _ _ _ _ _ q1251 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1253 := Oom.fuse_pos _ _ _ _ _ _ q1252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1249 q436
                                                have q1254 := Oom.fuse_right _ _ _ _ _ _ q397 q12 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                have q1255 := Oom.fuse_cancel _ _ _ _ _ _ q1254 q14 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                                have q1256 := Oom.fuse_both _ _ _ _ _ _ q1255 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1257 := Oom.fuse_pos _ _ _ _ _ _ q1256 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1253 q451
                                                have q1258 := Oom.fuse_right _ _ _ _ _ _ q22 q14 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                have q1259 := Oom.fuse_cancel _ _ _ _ _ _ q1258 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1260 := Oom.fuse_both _ _ _ _ _ _ q1259 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1261 := Oom.fuse_pos _ _ _ _ _ _ q1260 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1257 q466
                                                have q1262 := Oom.fuse_right _ _ _ _ _ _ q22 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1263 := Oom.fuse_cancel _ _ _ _ _ _ q1262 (Oom.L q177) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1264 := Oom.fuse_both _ _ _ _ _ _ q1263 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q1265 := Oom.fuse_pos _ _ _ _ _ _ q1264 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1261 q1211
                                                let q1266 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q186 (Oom.dot (Int.negSucc 0) q16 (Oom.dot (Int.negSucc 9999) q10 Oom.dotZ)))
                                                have q1267 := Oom.FM.Forward.constImp (Oom.Miss false q1266) _ q1265
                                                have q1268 := Oom.fuse_right _ _ _ _ _ _ q22 q10 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                have q1269 := Oom.fuse_cancel _ _ _ _ _ _ q1268 q205 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1270 := Oom.fuse_both _ _ _ _ _ _ q1269 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q1271 := Oom.fuse_pos _ _ _ _ _ _ q276 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q272
                                                have q1272 := Oom.fuse_pos _ _ _ _ _ _ q259 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1271 q361
                                                have q1273 := Oom.fuse_pos _ _ _ _ _ _ q255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1272 q376
                                                have q1274 := Oom.fuse_pos _ _ _ _ _ _ q1270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1273 q1230
                                                have q1275 := Oom.FM.Forward.constImp (Oom.Miss false q1266) _ q1274
                                                have q1276 := Oom.FM.Forward.lift3 _ _ _ _ q1197 q1232 q1267 q1275
                                                have q1277 := Oom.fuse_pos _ _ _ _ _ _ q1191 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1276)
                                                have q1278 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                have q1279 := Oom.fuse_right _ _ _ _ _ _ q474 q8 (Int.ofNat 4) (Int.negSucc 0) rfl
                                                have q1280 := Oom.fuse_left _ _ _ _ _ _ q1279 (Oom.L c.s) (Int.ofNat 4) (Int.ofNat 1) rfl
                                                have q1281 := Oom.fuse_cancel _ _ _ _ _ _ q1280 q185 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1282 := Oom.fuse_both _ _ _ _ _ _ q1281 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1283 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                                                have q1284 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1285 := Oom.fuse_left _ _ _ _ _ _ q1284 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1286 := Oom.fuse_cancel _ _ _ _ _ _ q1285 (Oom.L c.s) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1287 := Oom.fuse_both _ _ _ _ _ _ q1286 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1288 := Oom.fuse_cancel _ _ _ _ _ _ q22 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1289 := Oom.fuse_cancel _ _ _ _ _ _ q1288 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1290 := Oom.fuse_both _ _ _ _ _ _ q1289 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q1291 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
                                                have q1292 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) (Oom.dot (Int.ofNat 1) q8 Oom.dotZ)) :) q1291
                                                have q1293 := Oom.fuse_pos _ _ _ _ _ _ q1290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1292
                                                have q1294 := Oom.fuse_neg _ _ _ _ _ _ q1287 rfl rfl rfl false false q1293
                                                have q1295 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.s) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) Oom.dotZ))) :) _ q1283 q1294
                                                have q1296 := Oom.fuse_cancel _ _ _ _ _ _ q1288 (Oom.L c.s) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1297 := Oom.fuse_both _ _ _ _ _ _ q1296 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q1298 := Oom.fuse_pos _ _ _ _ _ _ q1297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1295)
                                                have q1299 := Oom.fuse_neg _ _ _ _ _ _ q1282 rfl rfl rfl false false q1298
                                                have q1300 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
                                                have q1301 := Oom.fuse_right _ _ _ _ _ _ q1300 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                  (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                have q1302 := Oom.fuse_cancel _ _ _ _ _ _ q1301 q8 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1303 := Oom.fuse_both _ _ _ _ _ _ q1302 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1304 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                have q1305 := Oom.fuse_cancel _ _ _ _ _ _ q1304 (Oom.V c.M) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1306 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                have q1307 := Oom.fuse_both _ _ _ _ _ _ q1305 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1306
                                                have q1308 := Oom.fuse_pos _ _ _ _ _ _ q1307 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q272
                                                have q1309 := Oom.fuse_pos _ _ _ _ _ _ q1303 rfl rfl rfl true _ q1308 q361
                                                have q1310 := Oom.fuse_cancel _ _ _ _ _ _ q1124 q185 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1311 := Oom.fuse_both _ _ _ _ _ _ q1310 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q1312 := Oom.fuse_neg _ _ _ _ _ _ q1311 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1309
                                                have q1313 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q185 (Oom.dot (Int.ofNat 4) (Oom.L c.s) Oom.dotZ))))
                                                  (Oom.Miss false q1176) _ q1278 q1299 q1312
                                                have q1314 := Oom.fuse_pos _ _ _ _ _ _ q1187 rfl rfl rfl true _ q1277 (Oom.FM.Forward.toHolds _ _ q1313)
                                                have q1315 := Oom.fuse_neg _ _ _ _ _ _ q1182 rfl rfl rfl false false q1314
                                                have q1316 := Oom.fuse_right _ _ _ _ _ _ q22 q8 (Int.negSucc 3) (Int.negSucc 3) rfl
                                                have q1317 := Oom.fuse_cancel _ _ _ _ _ _ q1316 q185 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1318 := Oom.fuse_both _ _ _ _ _ _ q1317 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q1319 := Oom.fuse_pos _ _ _ _ _ _ q1307 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q272
                                                have q1320 := Oom.fuse_pos _ _ _ _ _ _ q1303 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1319 q361
                                                have q1321 := Oom.fuse_pos _ _ _ _ _ _ q1318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1320 (Oom.FM.Forward.toHolds _ _ q498)
                                                have q1322 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q178 (Oom.dot (Int.negSucc 0) q16 (Oom.dot (Int.negSucc 9999) q10 (Oom.dot
                                                  (Int.ofNat 4) q8 Oom.dotZ)))))) _ q1321
                                                have q1323 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1178 q1315 q1322)
                                                have q1324 := Oom.fuse_cancel _ _ _ _ _ _ q1163 q178 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1325 := Oom.fuse_both _ _ _ _ _ _ q1324 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1326 := Oom.fuse_pos _ _ _ _ _ _ q1325 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1323
                                                have q1327 := Oom.fuse_neg _ _ _ _ _ _ q1173 rfl rfl rfl false false q1326
                                                have q1328 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1168 q1327)
                                                have q1329 := Oom.fuse_pos _ _ _ _ _ _ q1165 rfl rfl rfl true _ Oom.miss_zero q1328
                                                have q1330 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.q_eq c))
                                                have q1331 := Oom.fuse_right _ _ _ _ _ _ q5 q10 (Int.negSucc 19) (Int.ofNat 20) rfl
                                                have q1332 := Oom.fuse_right _ _ _ _ _ _ q1331 q12 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                have q1333 := Oom.fuse_left _ _ _ _ _ _ q1332 q543 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1334 := Oom.fuse_cancel _ _ _ _ _ _ q1333 q156 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1335 := Oom.fuse_both _ _ _ _ _ _ q1334 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q1336 := Oom.fuse_cancel _ _ _ _ _ _ q22 q10 (Int.ofNat 20) (Int.negSucc 19) rfl
                                                have q1337 := Oom.fuse_cancel _ _ _ _ _ _ q1336 q12 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                have q1338 := Oom.fuse_cancel _ _ _ _ _ _ q1337 q543 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1339 := Oom.fuse_both _ _ _ _ _ _ q1338 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1342 := Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.H / c.p ^ 20 :))
                                                have q1344 := fun (q1340 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q543 (Oom.dot (Int.negSucc 0) q557 (Oom.dot (Int.ofNat 1) (Oom.L c.H) Oom.dotZ)))))
                                                  (q1341 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q544)) => And.left q1342 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q543 _ _ _
                                                  (@Oom.Order.step _ _ _ q557 _ _ rfl) rfl) q1340) q1341
                                                have q1345 := Oom.fuse_left _ _ _ _ _ _ q1332 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1346 := Oom.fuse_left _ _ _ _ _ _ q1345 q557 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1347 := Oom.fuse_cancel _ _ _ _ _ _ q1346 q543 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1348 := Oom.fuse_both _ _ _ _ _ _ q1347 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1349 := Oom.fuse_left _ _ _ _ _ _ q1336 q12 (Int.negSucc 9) (Int.negSucc 9) rfl
                                                have q1350 := Oom.fuse_left _ _ _ _ _ _ q1349 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1351 := Oom.fuse_cancel _ _ _ _ _ _ q1350 q557 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1352 := Oom.fuse_both _ _ _ _ _ _ q1351 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1353 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.H_eq c))
                                                have q1354 := Oom.fuse_right _ _ _ _ _ _ q5 q12 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                have q1355 := Oom.fuse_left _ _ _ _ _ _ q1354 q574 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1356 := Oom.fuse_cancel _ _ _ _ _ _ q1355 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1357 := Oom.fuse_both _ _ _ _ _ _ q1356 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1358 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dH :))
                                                have q1359 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
                                                have q1360 := Oom.fuse_cancel _ _ _ _ _ _ q22 q12 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                have q1361 := Oom.fuse_cancel _ _ _ _ _ _ q1360 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1362 := Oom.fuse_both _ _ _ _ _ _ q1361 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q1363 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                have q1364 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) (Oom.dot (Int.ofNat 10) q12 Oom.dotZ))) q1363
                                                have q1365 := Oom.fuse_pos _ _ _ _ _ _ q1362 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1364
                                                have q1366 := Oom.fuse_left _ _ _ _ _ _ q1354 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1367 := Oom.fuse_cancel _ _ _ _ _ _ q1366 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1368 := Oom.fuse_both _ _ _ _ _ _ q1367 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1369 := Oom.fuse_neg _ _ _ _ _ _ q1368 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1365
                                                have q1370 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V c.dH) (Oom.dot (Int.ofNat 1) (Oom.V (10 * c.dJ)) Oom.dotZ)))) _ q1359 q1369
                                                have q1371 := Oom.fuse_cancel _ _ _ _ _ _ q1360 (Oom.V c.dH) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1372 := Oom.fuse_both _ _ _ _ _ _ q1371 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q1373 := Oom.fuse_pos _ _ _ _ _ _ q1372 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1370)
                                                have q1374 := Oom.fuse_left _ _ _ _ _ _ q1354 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1375 := Oom.fuse_cancel _ _ _ _ _ _ q1374 q574 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1376 := Oom.fuse_both _ _ _ _ _ _ q1375 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1377 := Oom.fuse_neg _ _ _ _ _ _ q1376 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1373
                                                have q1378 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q574 (Oom.dot (Int.ofNat 1) (Oom.V c.dH) Oom.dotZ)))) _ q1358 q1377
                                                have q1379 := Oom.fuse_cancel _ _ _ _ _ _ q1360 q574 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1380 := Oom.fuse_both _ _ _ _ _ _ q1379 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q1381 := Oom.fuse_pos _ _ _ _ _ _ q1380 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1378)
                                                have q1382 := Oom.fuse_neg _ _ _ _ _ _ q1357 rfl rfl rfl false false q1381
                                                have q1383 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.H) (Oom.dot (Int.ofNat 1) q574 Oom.dotZ)))) _ q1353 q1382
                                                have q1384 := Oom.fuse_cancel _ _ _ _ _ _ q1360 (Oom.L c.H) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                have q1385 := Oom.fuse_both _ _ _ _ _ _ q1384 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q1386 := Oom.fuse_pos _ _ _ _ _ _ q1385 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1383)
                                                have q1387 := Oom.fuse_pos _ _ _ _ _ _ q1352 rfl rfl rfl true _ q1386 (Oom.FM.Forward.toHolds _ _ q665)
                                                have q1388 := Oom.fuse_neg _ _ _ _ _ _ q1348 rfl rfl rfl false false q1387
                                                have q1389 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
                                                have q1390 := Oom.fuse_both _ _ _ _ _ _ q1389 q10 (Int.ofNat 20) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999979) rfl
                                                have q1391 := Oom.fuse_cancel _ _ _ _ _ _ q1390 q12 (Int.negSucc 9) (Int.ofNat 1) rfl
                                                have q1392 := Oom.fuse_both _ _ _ _ _ _ q1391 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1393 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980) (Int.ofNat 1)
                                                have q1394 := Oom.fuse_right _ _ _ _ _ _ q1393 q8 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999979999999999999999999) rfl
                                                have q1395 := Oom.fuse_cancel _ _ _ _ _ _ q1394 q10 (Int.negSucc 9999999999999999979) (Int.ofNat 1) rfl
                                                have q1396 := Oom.fuse_both _ _ _ _ _ _ q1395 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1397 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980000000000000000000) (Int.ofNat 1)
                                                have q1398 := Oom.fuse_right _ _ _ _ _ _ q1397 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                  (Int.negSucc 9999999999999999979999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                have q1399 := Oom.fuse_cancel _ _ _ _ _ _ q1398 q8 (Int.negSucc 9999999999999999979999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1400 := Oom.fuse_both _ _ _ _ _ _ q1399 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1401 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  (Int.ofNat 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                have q1402 := Oom.fuse_cancel _ _ _ _ _ _ q1401 (Oom.V c.M) (Int.negSucc 9999999999999999979999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                  (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1403 := @Eq.refl ℤ (Int.negSucc 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                have q1404 := Oom.fuse_both _ _ _ _ _ _ q1402 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1403
                                                have q1405 := Oom.fuse_pos _ _ _ _ _ _ q1404 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q272
                                                have q1406 := Oom.fuse_pos _ _ _ _ _ _ q1400 rfl rfl rfl true _ q1405 q361
                                                have q1407 := Oom.fuse_pos _ _ _ _ _ _ q1396 rfl rfl rfl true _ q1406 q376
                                                have q1408 := Oom.fuse_pos _ _ _ _ _ _ q1392 rfl rfl rfl true _ q1407 q436
                                                have q1409 := Oom.fuse_cancel _ _ _ _ _ _ q1332 q543 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1410 := Oom.fuse_both _ _ _ _ _ _ q1409 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1411 := Oom.fuse_neg _ _ _ _ _ _ q1410 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1408
                                                have q1412 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1344 q1388 q1411)
                                                have q1413 := Oom.fuse_pos _ _ _ _ _ _ q1339 rfl rfl rfl true _ Oom.miss_zero q1412
                                                have q1414 := Oom.fuse_neg _ _ _ _ _ _ q1335 rfl rfl rfl false false q1413
                                                have q1415 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q156 (Oom.dot (Int.ofNat 1) q543 Oom.dotZ)))) _ q1330 q1414
                                                have q1416 := Oom.fuse_pos _ _ _ _ _ _ q1161 rfl rfl rfl true _ q1329 (Oom.FM.Forward.toHolds _ _ q1415)
                                                have q1417 := Oom.fuse_neg _ _ _ _ _ _ q1155 rfl rfl rfl false false q1416
                                                have q1418 := Oom.fuse_right _ _ _ _ _ _ q22 q10 (Int.ofNat 20) (Int.ofNat 20) rfl
                                                have q1419 := Oom.fuse_right _ _ _ _ _ _ q1418 q12 (Int.negSucc 9) (Int.negSucc 9) rfl
                                                have q1420 := Oom.fuse_cancel _ _ _ _ _ _ q1419 q156 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1421 := Oom.fuse_both _ _ _ _ _ _ q1420 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1422 := Oom.fuse_pos _ _ _ _ _ _ q1404 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q272
                                                have q1423 := Oom.fuse_pos _ _ _ _ _ _ q1400 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1422 q361
                                                have q1424 := Oom.fuse_pos _ _ _ _ _ _ q1396 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1423 q376
                                                have q1425 := Oom.fuse_pos _ _ _ _ _ _ q1392 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1424 q436
                                                have q1426 := Oom.fuse_pos _ _ _ _ _ _ q1421 rfl rfl rfl false _ q1425 q674
                                                let q1427 := Oom.dot (Int.ofNat 10) q12 (Oom.dot (Int.negSucc 10019) q10 (Oom.dot (Int.ofNat 4) q8 Oom.dotZ))
                                                have q1428 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q126 (Oom.dot (Int.negSucc 0) q16 q1427)))) _ q1426
                                                have q1429 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1150 q1417 q1428)
                                                have q1430 := Oom.fuse_pos _ _ _ _ _ _ q1146 rfl rfl rfl true _ Oom.miss_zero q1429
                                                have q1431 := Oom.fuse_pos _ _ _ _ _ _ q1140 rfl rfl rfl true _ q1430 (Oom.FM.Forward.toHolds _ _ q862)
                                                have q1432 := Oom.fuse_neg _ _ _ _ _ _ q1132 rfl rfl rfl false false q1431
                                                have q1433 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                have q1434 := Oom.fuse_cancel _ _ _ _ _ _ q1433 (Oom.V c.M)
                                                  (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1435 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                have q1436 := Oom.fuse_both _ _ _ _ _ _ q1434 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1435
                                                have q1437 := Oom.fuse_pos _ _ _ _ _ _ q1436 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q272
                                                have q1438 := Oom.fuse_right _ _ _ _ _ _ q1233 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                  (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                have q1439 := Oom.fuse_cancel _ _ _ _ _ _ q1438 q8 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1440 := Oom.fuse_both _ _ _ _ _ _ q1439 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1441 := Oom.fuse_pos _ _ _ _ _ _ q1440 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1437 q361
                                                have q1442 := Oom.fuse_right _ _ _ _ _ _ q402 q8 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                have q1443 := Oom.fuse_cancel _ _ _ _ _ _ q1442 q10 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1444 := Oom.fuse_both _ _ _ _ _ _ q1443 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1445 := Oom.fuse_pos _ _ _ _ _ _ q1444 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1441 q376
                                                have q1446 := Oom.fuse_right _ _ _ _ _ _ q397 q10 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                have q1447 := Oom.fuse_cancel _ _ _ _ _ _ q1446 q12 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                                have q1448 := Oom.fuse_both _ _ _ _ _ _ q1447 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1449 := Oom.fuse_pos _ _ _ _ _ _ q1448 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1445 q436
                                                have q1450 := Oom.fuse_right _ _ _ _ _ _ q22 q12 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                have q1451 := Oom.fuse_cancel _ _ _ _ _ _ q1450 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1452 := Oom.fuse_both _ _ _ _ _ _ q1451 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1453 := Oom.fuse_pos _ _ _ _ _ _ q1452 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1449 q451
                                                have q1454 := Oom.fuse_right _ _ _ _ _ _ q22 q14 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1455 := Oom.fuse_cancel _ _ _ _ _ _ q1454 q125 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1456 := Oom.fuse_both _ _ _ _ _ _ q1455 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q1457 := Oom.fuse_pos _ _ _ _ _ _ q1456 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1453 q728
                                                have q1458 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q67 (Oom.dot (Int.negSucc 0) q16 (Oom.dot (Int.ofNat 1) q14 q1427))))) _ q1457
                                                have q1459 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1123 q1432 q1458)
                                                have q1460 := Oom.fuse_pos _ _ _ _ _ _ q1094 rfl rfl rfl true _ q1113 q1459
                                                have q1461 := Oom.fuse_neg _ _ _ _ _ _ q1086 rfl rfl rfl false false q1460
                                                have q1462 := Oom.fuse_right _ _ _ _ _ _ q22 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1463 := Oom.fuse_cancel _ _ _ _ _ _ q1462 q68 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1464 := Oom.fuse_both _ _ _ _ _ _ q1463 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
                                                have q1465 := Oom.fuse_pos _ _ _ _ _ _ q104 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q115
                                                have q1466 := Oom.fuse_pos _ _ _ _ _ _ q1464 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1465 (Oom.FM.Forward.toHolds _ _ q1110)
                                                let q1467 := Oom.dot (Int.ofNat 4) q8 q1098
                                                let q1468 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q62 (Oom.dot (Int.negSucc 0) q16 (Oom.dot (Int.ofNat 1) q14 (Oom.dot (Int.ofNat 10) q12 (Oom.dot
                                                  (Int.negSucc 10019) q10 q1467)))))
                                                have q1469 := Oom.FM.Forward.constImp (Oom.Miss false q1468) _ q1466
                                                have q1470 := Oom.fuse_right _ _ _ _ _ _ q22 q8 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                have q1471 := Oom.fuse_right _ _ _ _ _ _ q1470 q10 (Int.negSucc 10019) (Int.negSucc 10019) rfl
                                                have q1472 := Oom.fuse_right _ _ _ _ _ _ q1471 q12 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                have q1473 := Oom.fuse_right _ _ _ _ _ _ q1472 q14 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1474 := Oom.fuse_right _ _ _ _ _ _ q1473 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1475 := Oom.fuse_cancel _ _ _ _ _ _ q1474 q67 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1476 := Oom.fuse_both _ _ _ _ _ _ q1475 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q1477 := Oom.fuse_pos _ _ _ _ _ _ q755 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q272
                                                have q1478 := Oom.fuse_pos _ _ _ _ _ _ q751 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1477 q361
                                                have q1479 := Oom.fuse_pos _ _ _ _ _ _ q746 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1478 q376
                                                have q1480 := Oom.fuse_pos _ _ _ _ _ _ q741 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1479 q436
                                                have q1481 := Oom.fuse_pos _ _ _ _ _ _ q736 rfl rfl rfl false _ q1480 q451
                                                have q1482 := Oom.fuse_pos _ _ _ _ _ _ q763 rfl rfl rfl false _ q1481 q466
                                                have q1483 := Oom.fuse_pos _ _ _ _ _ _ q1476 rfl rfl rfl false _ q1482 q1459
                                                have q1484 := Oom.FM.Forward.constImp (Oom.Miss false q1468) _ q1483
                                                have q1485 := Oom.FM.Forward.lift3 _ _ _ _ q1077 q1461 q1469 q1484
                                                have q1486 := Oom.fuse_cancel _ _ _ _ _ _ q1057 q62 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1487 := Oom.fuse_both _ _ _ _ _ _ q1486 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1488 := Oom.fuse_pos _ _ _ _ _ _ q1487 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1485)
                                                have q1489 := Oom.fuse_left _ _ _ _ _ _ q1066 q62 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1490 := Oom.fuse_cancel _ _ _ _ _ _ q1489 q34 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1491 := Oom.fuse_both _ _ _ _ _ _ q1490 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1492 := Oom.fuse_neg _ _ _ _ _ _ q1491 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1488
                                                have q1493 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1072 q1492)
                                                have q1494 := Oom.fuse_cancel _ _ _ _ _ _ q1057 q34 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1495 := Oom.fuse_both _ _ _ _ _ _ q1494 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1496 := Oom.fuse_pos _ _ _ _ _ _ q1495 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1493
                                                have q1497 := Oom.fuse_neg _ _ _ _ _ _ q1069 rfl rfl rfl false false q1496
                                                have q1498 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1062 q1497)
                                                have q1499 := Oom.fuse_pos _ _ _ _ _ _ q1059 rfl rfl rfl true _ Oom.miss_zero q1498
                                                have q1502 := fun (q1500 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1034 (Oom.dot (Int.negSucc 0) q33 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                  (Oom.eq_bwd _ _ (Nat.card_fin q3))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q33 q1034 _ _ rfl) q1500)
                                                have q1503 := Oom.fuse_right _ _ _ _ _ _ q5 q10 (Int.ofNat 13) (Int.negSucc 12) rfl
                                                have q1504 := Oom.fuse_right _ _ _ _ _ _ q1503 q14 (Int.negSucc 1) (Int.ofNat 2) rfl
                                                have q1505 := Oom.fuse_left _ _ _ _ _ _ q1504 q33 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1506 := Oom.fuse_cancel _ _ _ _ _ _ q1505 q1034 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1507 := Oom.fuse_both _ _ _ _ _ _ q1506 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q1508 := Oom.fuse_cancel _ _ _ _ _ _ q22 q10 (Int.negSucc 12) (Int.ofNat 13) rfl
                                                have q1509 := Oom.fuse_cancel _ _ _ _ _ _ q1508 q14 (Int.ofNat 2) (Int.negSucc 1) rfl
                                                have q1510 := Oom.fuse_cancel _ _ _ _ _ _ q1509 q33 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1511 := Oom.fuse_both _ _ _ _ _ _ q1510 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1514 := fun (q1512 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q33 q833))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ q3 rfl) (@Oom.Order.restore _ _ _ _
                                                  (@Oom.Order.step _ _ q821 q33 _ q833 rfl) q1512)
                                                let q1517 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q830 Oom.dotZ)
                                                have q1519 := fun (q1515 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q821 (Oom.dot (Int.ofNat 1) q830 q897)))) (q1516 : Oom.Miss false q1517) =>
                                                  Oom.Laws.L_div_exact _ _ _ rfl (Binary.pow 2 q1121) (Binary.pow 13 q562) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q821 _ _ _ (@Oom.Order.step _ _ q831 q830 _ q897 rfl) rfl) q1515) q1516
                                                have q1520 := Oom.fuse_left _ _ _ _ _ _ q1504 q831 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1521 := Oom.fuse_left _ _ _ _ _ _ q1520 q830 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1522 := Oom.fuse_cancel _ _ _ _ _ _ q1521 q821 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1523 := Oom.fuse_both _ _ _ _ _ _ q1522 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1524 := Oom.fuse_left _ _ _ _ _ _ q1508 q14 (Int.ofNat 2) (Int.ofNat 2) rfl
                                                have q1525 := Oom.fuse_left _ _ _ _ _ _ q1524 q831 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1526 := Oom.fuse_cancel _ _ _ _ _ _ q1525 q830 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1527 := Oom.fuse_both _ _ _ _ _ _ q1526 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1528 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.T ^ 2 :)) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                                                have q1529 := Oom.fuse_right _ _ _ _ _ _ q845 q14 (Int.negSucc 1) (Int.ofNat 1) rfl
                                                have q1530 := Oom.fuse_left _ _ _ _ _ _ q1529 q125 (Int.negSucc 1) (Int.negSucc 0) rfl
                                                have q1531 := Oom.fuse_cancel _ _ _ _ _ _ q1530 q831 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                have q1532 := Oom.fuse_both _ _ _ _ _ _ q1531 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1533 := Oom.fuse_neg _ _ _ _ _ _ q1532 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q721 q125 _ _ (@Eq.refl ℤ
                                                  (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero q728)
                                                have q1534 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q831 (Oom.dot (Int.negSucc 1) q125 Oom.dotZ)))) _ q1528 q1533
                                                have q1535 := Oom.fuse_cancel _ _ _ _ _ _ q22 q14 (Int.ofNat 2) (Int.negSucc 1) rfl
                                                have q1536 := Oom.fuse_cancel _ _ _ _ _ _ q1535 q831 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1537 := Oom.fuse_both _ _ _ _ _ _ q1536 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                have q1538 := Oom.fuse_pos _ _ _ _ _ _ q1537 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1534)
                                                have q1539 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ 13 :)) _ (@Eq.refl ℕ 13) (@Eq.refl Bool true)
                                                have q1540 := Oom.fuse_right _ _ _ _ _ _ q904 q10 (Int.ofNat 13) (Int.negSucc 0) rfl
                                                have q1541 := Oom.fuse_left _ _ _ _ _ _ q1540 q230 (Int.ofNat 13) (Int.ofNat 1) rfl
                                                have q1542 := Oom.fuse_cancel _ _ _ _ _ _ q1541 q830 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1543 := Oom.fuse_both _ _ _ _ _ _ q1542 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1544 := Oom.fuse_neg _ _ _ _ _ _ q1543 rfl rfl rfl false false q250
                                                have q1545 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 13) (Int.ofNat 1)
                                                have q1546 := Oom.fuse_right _ _ _ _ _ _ q1545 q8 (Int.negSucc 999999999999999999) (Int.negSucc 12999999999999999999) rfl
                                                have q1547 := Oom.fuse_cancel _ _ _ _ _ _ q1546 q10 (Int.negSucc 12) (Int.ofNat 1) rfl
                                                have q1548 := Oom.fuse_both _ _ _ _ _ _ q1547 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1549 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 13000000000000000000) (Int.ofNat 1)
                                                have q1550 := Oom.fuse_right _ _ _ _ _ _ q1549 (Oom.V c.M) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                  (Int.negSucc 12999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                have q1551 := Oom.fuse_cancel _ _ _ _ _ _ q1550 q8 (Int.negSucc 12999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1552 := Oom.fuse_both _ _ _ _ _ _ q1551 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1553 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 13000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                  (Int.ofNat 13000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                have q1554 := Oom.fuse_cancel _ _ _ _ _ _ q1553 (Oom.V c.M) (Int.negSucc 12999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                  (Int.ofNat 0))
                                                have q1555 := @Eq.refl ℤ (Int.negSucc 13000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                have q1556 := Oom.fuse_both _ _ _ _ _ _ q1554 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1555
                                                have q1557 := Oom.fuse_pos _ _ _ _ _ _ q1556 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q272
                                                have q1558 := Oom.fuse_pos _ _ _ _ _ _ q1552 rfl rfl rfl true _ q1557 q361
                                                have q1559 := Oom.fuse_pos _ _ _ _ _ _ q1548 rfl rfl rfl true _ q1558 q376
                                                have q1560 := Oom.fuse_cancel _ _ _ _ _ _ q1503 q830 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1561 := Oom.fuse_both _ _ _ _ _ _ q1560 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q1562 := Oom.fuse_neg _ _ _ _ _ _ q1561 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1559
                                                have q1563 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q830 (Oom.dot (Int.ofNat 13) q230 Oom.dotZ))))
                                                  (Oom.Miss false q1517) _ q1539 q1544 q1562
                                                have q1564 := Oom.fuse_pos _ _ _ _ _ _ q1527 rfl rfl rfl true _ q1538 (Oom.FM.Forward.toHolds _ _ q1563)
                                                have q1565 := Oom.fuse_neg _ _ _ _ _ _ q1523 rfl rfl rfl false false q1564
                                                have q1566 := Oom.fuse_right _ _ _ _ _ _ q22 q10 (Int.negSucc 12) (Int.negSucc 12) rfl
                                                have q1567 := Oom.fuse_cancel _ _ _ _ _ _ q1566 q830 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1568 := Oom.fuse_both _ _ _ _ _ _ q1567 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                have q1569 := Oom.fuse_pos _ _ _ _ _ _ q1556 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q272
                                                have q1570 := Oom.fuse_pos _ _ _ _ _ _ q1552 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1569 q361
                                                have q1571 := Oom.fuse_pos _ _ _ _ _ _ q1548 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1570 q376
                                                have q1572 := Oom.fuse_pos _ _ _ _ _ _ q1568 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1571 (Oom.FM.Forward.toHolds _ _ q910)
                                                have q1573 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q821 (Oom.dot (Int.negSucc 1) q14 (Oom.dot (Int.ofNat 13) q10 Oom.dotZ))))) _ q1572
                                                have q1574 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1519 q1565 q1573)
                                                have q1575 := Oom.fuse_cancel _ _ _ _ _ _ q1509 q821 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1576 := Oom.fuse_both _ _ _ _ _ _ q1575 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1577 := Oom.fuse_pos _ _ _ _ _ _ q1576 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1574
                                                have q1578 := Oom.fuse_left _ _ _ _ _ _ q1504 q821 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1579 := Oom.fuse_cancel _ _ _ _ _ _ q1578 q33 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1580 := Oom.fuse_both _ _ _ _ _ _ q1579 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1581 := Oom.fuse_neg _ _ _ _ _ _ q1580 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1577
                                                have q1582 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1514 q1581)
                                                have q1583 := Oom.fuse_pos _ _ _ _ _ _ q1511 rfl rfl rfl true _ Oom.miss_zero q1582
                                                have q1584 := Oom.fuse_neg _ _ _ _ _ _ q1507 rfl rfl rfl false false q1583
                                                have q1585 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1502 q1584)
                                                have q1586 := Oom.fuse_pos _ _ _ _ _ _ q1053 rfl rfl rfl true _ q1499 q1585
                                                have q1587 := Oom.fuse_neg _ _ _ _ _ _ q1044 rfl rfl rfl false false q1586
                                                have q1588 := Oom.fuse_right _ _ _ _ _ _ q1462 q8 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                have q1589 := Oom.fuse_right _ _ _ _ _ _ q1588 q10 (Int.negSucc 10019) (Int.negSucc 10019) rfl
                                                have q1590 := Oom.fuse_right _ _ _ _ _ _ q1589 q12 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                have q1591 := Oom.fuse_right _ _ _ _ _ _ q1590 q14 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1592 := Oom.fuse_right _ _ _ _ _ _ q1591 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1593 := Oom.fuse_cancel _ _ _ _ _ _ q1592 q1035 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1594 := Oom.fuse_both _ _ _ _ _ _ q1593 Oom.dotU (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
                                                have q1595 := Oom.fuse_pos _ _ _ _ _ _ q795 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q272
                                                have q1596 := Oom.fuse_pos _ _ _ _ _ _ q799 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1595 q115
                                                have q1597 := Oom.fuse_pos _ _ _ _ _ _ q803 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1596 q361
                                                have q1598 := Oom.fuse_pos _ _ _ _ _ _ q791 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1597 q376
                                                have q1599 := Oom.fuse_pos _ _ _ _ _ _ q787 rfl rfl rfl false _ q1598 q436
                                                have q1600 := Oom.fuse_pos _ _ _ _ _ _ q782 rfl rfl rfl false _ q1599 q451
                                                have q1601 := Oom.fuse_pos _ _ _ _ _ _ q775 rfl rfl rfl false _ q1600 q466
                                                have q1602 := Oom.fuse_pos _ _ _ _ _ _ q1594 rfl rfl rfl false _ q1601 q1498
                                                let q1603 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1030 (Oom.dot (Int.negSucc 0) q16 (Oom.dot (Int.negSucc 0) q14 (Oom.dot (Int.ofNat 10) q12 (Oom.dot
                                                  (Int.negSucc 10006) q10 q1467)))))
                                                have q1604 := Oom.FM.Forward.constImp (Oom.Miss false q1603) _ q1602
                                                have q1605 := Oom.fuse_right _ _ _ _ _ _ q22 q10 (Int.ofNat 13) (Int.ofNat 13) rfl
                                                have q1606 := Oom.fuse_right _ _ _ _ _ _ q1605 q14 (Int.negSucc 1) (Int.negSucc 1) rfl
                                                have q1607 := Oom.fuse_cancel _ _ _ _ _ _ q1606 q1034 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1608 := Oom.fuse_both _ _ _ _ _ _ q1607 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                have q1609 := Oom.fuse_pos _ _ _ _ _ _ q929 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q272
                                                have q1610 := Oom.fuse_pos _ _ _ _ _ _ q925 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1609 q361
                                                have q1611 := Oom.fuse_pos _ _ _ _ _ _ q920 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1610 q376
                                                have q1612 := Oom.fuse_pos _ _ _ _ _ _ q935 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1611 q436
                                                have q1613 := Oom.fuse_pos _ _ _ _ _ _ q916 rfl rfl rfl false _ q1612 q451
                                                have q1614 := Oom.fuse_pos _ _ _ _ _ _ q1608 rfl rfl rfl false _ q1613 q1585
                                                have q1615 := Oom.FM.Forward.constImp (Oom.Miss false q1603) _ q1614
                                                have q1616 := Oom.FM.Forward.lift3 _ _ _ _ q1040 q1587 q1604 q1615
                                                have q1617 := Oom.fuse_cancel _ _ _ _ _ _ q1010 q1030 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1618 := Oom.fuse_both _ _ _ _ _ _ q1617 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1619 := Oom.fuse_pos _ _ _ _ _ _ q1618 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1616)
                                                have q1620 := Oom.fuse_left _ _ _ _ _ _ q1022 q1030 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1621 := Oom.fuse_cancel _ _ _ _ _ _ q1620 (Oom.L (Nat.card (Fin q2 × Fin q3))) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1622 := Oom.fuse_both _ _ _ _ _ _ q1621 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1623 := Oom.fuse_neg _ _ _ _ _ _ q1622 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1619
                                                have q1624 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1032 q1623)
                                                have q1625 := Oom.fuse_cancel _ _ _ _ _ _ q1010 (Oom.L (Nat.card (Fin q2 × Fin q3))) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1626 := Oom.fuse_both _ _ _ _ _ _ q1625 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1627 := Oom.fuse_pos _ _ _ _ _ _ q1626 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1624
                                                have q1628 := Oom.fuse_left _ _ _ _ _ _ q1022 (Oom.L (Nat.card (Fin q2 × Fin q3))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                have q1629 := Oom.fuse_cancel _ _ _ _ _ _ q1628 q1014 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1630 := Oom.fuse_both _ _ _ _ _ _ q1629 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                have q1631 := Oom.fuse_neg _ _ _ _ _ _ q1630 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1627
                                                have q1632 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1028 q1631)
                                                have q1633 := Oom.fuse_cancel _ _ _ _ _ _ q1010 q1014 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                have q1634 := Oom.fuse_both _ _ _ _ _ _ q1633 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                have q1635 := Oom.fuse_pos _ _ _ _ _ _ q1634 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1632
                                                have q1636 := Oom.fuse_neg _ _ _ _ _ _ q1025 rfl rfl rfl true true q1635
                                                have q1640 := fun (q1 : Nat.lt (Fintype.card (Fin q2 × Fin q3)) (Fintype.card B)) => have q1016 := (fun (q1013 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q19
                                                  (Oom.dot (Int.negSucc 0) q1014 Oom.dotZ)))) => And.left (@Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1014 q19 _ _ rfl) q1013) :);
                                                  have q1637 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1016 q1636) :); have q1638 := (Oom.fuse_pos _ _ _ _ _ _ q1012 rfl rfl rfl false _ Oom.miss_zero q1637 :);
                                                  (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card B)) Oom.dotZ)))) _ q4 q1004 q1638 :)
                                                exact Nat.le_of_not_gt q1640))
  let k (b : B) := start + (e b).2.val
  let loc (b : B) : c.Inner := ((e b).1, ⟨k b, by unfold k; omega⟩)
  have inj : Function.Injective loc := by
    intro a b eq
    simp only [loc, Prod.mk.injEq, Fin.mk.injEq, k, Nat.add_left_cancel_iff] at eq
    exact e.injective (Prod.ext eq.1 (Fin.ext eq.2))
  refine ⟨⟨⟨loc, inj⟩, start, fun b => ?_⟩, rfl⟩
  change k b ∈ _
  rw [mem_Ico]
  unfold k
  omega

/-- Read word at lane. -/
def Offset.see (o : Offset c Y) (x : Bits c.q) (y : Y) : Word c :=
  fun b => x (o.bit (y, b))

lemma Offset.read (o : Offset c Y) (i : c.Size) (y : Y) :
    Read (fun x => o.see (x i) y) (fun _ => word c) :=
  (Read.array (fun b => Read.bit i (o.bit (y, b)))).le (by simp)

namespace Placement

variable (p : Placement c B)

/-- Per-page cost of using these locations once. -/
lemma charge [Fintype B] (a : c.Page) : (∑ b, if (p.loc b).1 = a then 1 else 0) ≤ strip c := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  apply le_trans (card_le_card_of_injOn (fun b => depth (p.loc b))
      (fun b _ => p.assign b) ?_)
  · simp
  · intro b hb b' hb' eq
    exact p.loc.injective (Prod.ext ((mem_filter.mp hb).2.trans
      (mem_filter.mp hb').2.symm) (Fin.ext eq))

variable [Finite B] [Finite Y] (o : Offset c Y)

/-- Tape for an entire file. -/
def tape : Tape c (B × Y → Word c) where
  I := (B × Y) × Fin (word c)
  loc := {
    toFun i := (p.loc i.1.1, o.bit (i.1.2, i.2))
    inj' := by
      rintro ⟨⟨b, y⟩, i⟩ ⟨⟨d, z⟩, j⟩ h
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl }
  project := Equiv.curry ..

lemma before : (p.tape o).Before (p.start + strip c) :=
  fun i => (mem_Ico.mp (p.assign i.1.1)).2

lemma after : (p.tape o).After p.start :=
  fun i => (mem_Ico.mp (p.assign i.1.1)).1

lemma get (u) (b y) : (p.tape o).get u (b, y) = o.see (u (p.loc b)) y := rfl

end OAI.NumberTheory.HeckeWeil.Flats.Press.Placement
