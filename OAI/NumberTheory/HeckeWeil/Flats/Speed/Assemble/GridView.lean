-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Lengths
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Hide

/-!
# Viewing cell inputs on the splice layout
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

namespace Splice

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
variable {c : Scale} {s : Stage c}

/-- View each trail with
* direct variable at owner center
* opposite-path variables on edge points
* plus the innermost (index zero) also seen at owner center.
-/
def hidden (s : Stage c) : View (Point c.k) (Hidden s) :=
  View.pi fun l =>
    (View.atom (center l.1) _).prod (View.pi fun j =>
      joint (edge l j) (if j = 0 then center l.1 else edge l j) _)

def tailFee (l : Line s) : ℝ := X l * s.src.B

lemma bits (s : Stage c) : Nat.clog 2 (Nat.card s.Bundle) = s.src.B := by
  rw [Nat.card_fun, show Nat.card Bool = 2 by simp, Nat.clog_pow _ _ (by decide)]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Level.B s.src
   let q3 := s.src.t
   let q4 := c.P / c.q / c.T
   let q5 := Nat.card (Fin q3 × Fin q4 × Fin c.T × Fin c.q)
   let q6 := Oom.V c.dp
   have q7 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q8 := Oom.fuse_right _ _ _ _ _ _ q7 (Oom.V s.src.tBits) (Int.ofNat 1) (Int.negSucc 0) rfl
   let q9 := Oom.V c.S
   have q10 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.negSucc 3) (Int.ofNat 4) rfl
   have q11 := Oom.fuse_right _ _ _ _ _ _ q10 q6 (Int.ofNat 10000) (Int.negSucc 9999) (@Eq.refl ℤ (Int.negSucc 9999))
   let q12 := Oom.V c.h
   have q13 := Oom.fuse_right _ _ _ _ _ _ q11 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q14 := Nat.card (Fin q4 × Fin c.T × Fin c.q)
   let q15 := Oom.L (Nat.card (Fin q3) * q14)
   have q16 := Oom.fuse_left _ _ _ _ _ _ q13 q15 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q17 := Oom.L q5
   have q18 := Oom.fuse_cancel _ _ _ _ _ _ q16 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q20 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V s.src.tBits) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q9 (Int.ofNat 4) (Int.negSucc 3) rfl
   have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q6 (Int.negSucc 9999) (Int.ofNat 10000) (@Eq.refl ℤ (Int.ofNat 0))
   have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q28 := Oom.L q14
   let q29 := Oom.L (Nat.card (Fin q3))
   let q31 := Oom.dot (Int.negSucc 0) q15 Oom.dotZ
   have q33 := fun (q27 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q15 (Oom.dot (Int.ofNat 1) q28 (Oom.dot (Int.ofNat 1) q29 Oom.dotZ))))) (q30 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q31)) =>
     And.left (@Oom.Laws.L_mulRow_up _ q14 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q15 _ _ _ (@Oom.Order.step _ _ q29 q28 _ _ rfl) rfl) q27) q30
   have q34 := Oom.fuse_left _ _ _ _ _ _ q13 q29 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q35 := Oom.fuse_left _ _ _ _ _ _ q34 q28 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 q15 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q38 := Oom.fuse_left _ _ _ _ _ _ q20 (Oom.V s.src.tBits) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q39 := Oom.fuse_cancel _ _ _ _ _ _ q38 q9 (Int.ofNat 4) (Int.negSucc 3) rfl
   have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q6 (Int.negSucc 9999) (Int.ofNat 10000) (@Eq.refl ℤ (Int.ofNat 0))
   have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q42 := Oom.fuse_left _ _ _ _ _ _ q41 q29 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q43 := Oom.fuse_cancel _ _ _ _ _ _ q42 q28 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q45 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q3))
   have q46 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Level.t_pow c s.src))
   let q47 := Oom.L q3
   have q48 := Oom.fuse_left _ _ _ _ _ _ q8 (Oom.L (2 ^ s.src.tBits) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 q47 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q51 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.L (2 ^ s.src.tBits) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q53 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ s.src.tBits :))
   have q54 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ s.src.tBits)) (Oom.dot (Int.ofNat 1) (Oom.V s.src.tBits) Oom.dotZ)) :) q53
   have q55 := Oom.fuse_pos _ _ _ _ _ _ q52 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q54
   have q56 := Oom.fuse_neg _ _ _ _ _ _ q50 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q55
   have q57 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q47 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ s.src.tBits)) Oom.dotZ))) :) _ q46 q56
   have q58 := Oom.fuse_cancel _ _ _ _ _ _ q21 q47 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q60 := Oom.fuse_pos _ _ _ _ _ _ q59 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q57)
   have q61 := Oom.fuse_left _ _ _ _ _ _ q8 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q29 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q63 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q64 := Oom.fuse_neg _ _ _ _ _ _ q63 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q60
   have q65 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q29 (Oom.dot (Int.ofNat 1) q47 Oom.dotZ)))) _ q45 q64
   have q66 := Oom.fuse_cancel _ _ _ _ _ _ q21 q29 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q68 := Oom.fuse_pos _ _ _ _ _ _ q67 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q65)
   let q69 := Nat.card (Fin q4)
   let q70 := Oom.L (q69 * Nat.card (Fin c.T × Fin c.q))
   have q71 := Oom.fuse_right _ _ _ _ _ _ q7 q9 (Int.negSucc 3) (Int.ofNat 4) rfl
   have q72 := Oom.fuse_right _ _ _ _ _ _ q71 q6 (Int.ofNat 10000) (Int.negSucc 9999) rfl
   have q73 := Oom.fuse_right _ _ _ _ _ _ q72 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q74 := Oom.fuse_left _ _ _ _ _ _ q73 q70 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q77 := Oom.fuse_cancel _ _ _ _ _ _ q20 q9 (Int.ofNat 4) (Int.negSucc 3) rfl
   have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 q6 (Int.negSucc 9999) (Int.ofNat 10000) rfl
   have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q80 := Oom.fuse_cancel _ _ _ _ _ _ q79 q70 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q83 := Oom.L (Nat.card (Fin c.T × Fin c.q))
   let q84 := Oom.L q69
   let q86 := Oom.dot (Int.negSucc 0) q70 Oom.dotZ
   have q88 := fun (q82 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q70 (Oom.dot (Int.ofNat 1) q83 (Oom.dot (Int.ofNat 1) q84 Oom.dotZ))))) (q85 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q86)) =>
     And.left (@Oom.Laws.L_mulRow_up q69 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q70 _ _ _ (@Oom.Order.step _ _ q84 q83 _ _ rfl) rfl) q82) q85
   have q89 := Oom.fuse_left _ _ _ _ _ _ q73 q84 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q90 := Oom.fuse_left _ _ _ _ _ _ q89 q83 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 q70 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q93 := Oom.V c.dT
   have q94 := Oom.fuse_left _ _ _ _ _ _ q20 q9 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q95 := Oom.fuse_both _ _ _ _ _ _ q94 q6 (Int.negSucc 9999) (Int.negSucc 19) (Int.negSucc 10019) rfl
   let q96 := Oom.V c.dJ
   have q97 := Oom.fuse_right _ _ _ _ _ _ q95 q96 (Int.ofNat 10) (Int.ofNat 10) rfl
   have q98 := Oom.fuse_right _ _ _ _ _ _ q97 q93 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q99 := Oom.fuse_left _ _ _ _ _ _ q98 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q100 := Oom.fuse_left _ _ _ _ _ _ q99 q84 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q101 := Oom.fuse_cancel _ _ _ _ _ _ q100 q83 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q103 := Oom.fuse_cancel _ _ _ _ _ _ q77 q6 (Int.negSucc 10019) (Int.ofNat 10020) rfl
   have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 q96 (Int.ofNat 10) (Int.negSucc 9) rfl
   have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 q93 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q106 := Oom.fuse_cancel _ _ _ _ _ _ q105 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q107 := Oom.fuse_cancel _ _ _ _ _ _ q106 q84 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q109 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q4))
   have q110 := Oom.fuse_right _ _ _ _ _ _ q71 q6 (Int.ofNat 10020) (Int.negSucc 10019) rfl
   have q111 := Oom.fuse_right _ _ _ _ _ _ q110 q96 (Int.negSucc 9) (Int.ofNat 10) rfl
   have q112 := Oom.fuse_right _ _ _ _ _ _ q111 q93 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q113 := Oom.fuse_right _ _ _ _ _ _ q112 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   let q114 := Oom.L q4
   have q115 := Oom.fuse_left _ _ _ _ _ _ q113 q114 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 q84 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q118 := And.left (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ q4))
   let q119 := Oom.L (c.P / c.q)
   let q120 := Oom.L c.T
   have q121 := Oom.fuse_left _ _ _ _ _ _ q112 q120 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q122 := Oom.fuse_right _ _ _ _ _ _ q121 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q123 := Oom.fuse_left _ _ _ _ _ _ q122 q119 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 q114 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q126 := Oom.fuse_left _ _ _ _ _ _ q104 q93 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q127 := Oom.fuse_left _ _ _ _ _ _ q126 q120 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q128 := Oom.fuse_cancel _ _ _ _ _ _ q127 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q129 := Oom.fuse_cancel _ _ _ _ _ _ q128 q119 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q133 := fun (q131 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q120 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.T_eq c)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q120 _ _ rfl) q131)
   have q134 := Oom.fuse_right _ _ _ _ _ _ q7 q93 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q135 := Oom.fuse_left _ _ _ _ _ _ q134 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q136 := Oom.fuse_cancel _ _ _ _ _ _ q135 q120 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q138 := Oom.fuse_cancel _ _ _ _ _ _ q20 q93 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q139 := Oom.fuse_cancel _ _ _ _ _ _ q138 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q140 := Oom.fuse_both _ _ _ _ _ _ q139 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q141 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT :))
   have q142 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.negSucc 0) q93 Oom.dotZ)) :) q141
   have q143 := Oom.fuse_pos _ _ _ _ _ _ q140 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q142
   have q144 := Oom.fuse_neg _ _ _ _ _ _ q137 rfl rfl rfl false false q143
   have q145 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q133 q144)
   have q146 := Oom.fuse_cancel _ _ _ _ _ _ q138 q120 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q148 := Oom.fuse_pos _ _ _ _ _ _ q147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q145
   let q150 := Oom.L c.q
   let q151 := Oom.L c.P
   have q154 := fun (q149 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q119 (Oom.dot (Int.negSucc 0) q150 (Oom.dot (Int.ofNat 1) q151 Oom.dotZ))))) (q152 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q119 Oom.dotZ))) => And.left (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.P / c.q))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q119 _ _ _ (@Oom.Order.step _ _ q151 q150 _ _ rfl) rfl) q149) q152
   have q155 := Oom.fuse_right _ _ _ _ _ _ q111 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q156 := Oom.fuse_left _ _ _ _ _ _ q155 q151 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q157 := Oom.fuse_left _ _ _ _ _ _ q156 q150 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 q119 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q160 := Oom.fuse_both _ _ _ _ _ _ q94 q6 (Int.negSucc 10019) (Int.ofNat 20) (Int.negSucc 9999) rfl
   have q161 := Oom.fuse_cancel _ _ _ _ _ _ q160 q96 (Int.ofNat 10) (Int.negSucc 9) rfl
   have q162 := Oom.fuse_left _ _ _ _ _ _ q161 q12 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q163 := Oom.fuse_left _ _ _ _ _ _ q162 q151 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q164 := Oom.fuse_cancel _ _ _ _ _ _ q163 q150 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q167 := 2 ^ c.h
   let q168 := Oom.L (q167 * c.h / c.s ^ 4)
   let q169 := Oom.L (c.s ^ 4)
   let q170 := Oom.L (q167 * c.h)
   let q172 := Oom.dot (Int.negSucc 0) q168 Oom.dotZ
   have q174 := fun (q166 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q168 (Oom.dot (Int.negSucc 0) q169 (Oom.dot (Int.ofNat 1) q170 Oom.dotZ))))) (q171 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU q172)) => And.left (@Oom.Laws.L_div_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q168 _ _ _ (@Oom.Order.step _ _ q170 q169 _ _ rfl) rfl) q166) q171
   have q175 := Oom.fuse_left _ _ _ _ _ _ q73 q170 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q176 := Oom.fuse_left _ _ _ _ _ _ q175 q169 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q177 := Oom.fuse_cancel _ _ _ _ _ _ q176 q168 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q179 := Oom.fuse_left _ _ _ _ _ _ q77 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
   have q180 := Oom.fuse_left _ _ _ _ _ _ q179 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q181 := Oom.fuse_left _ _ _ _ _ _ q180 q170 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q182 := Oom.fuse_cancel _ _ _ _ _ _ q181 q169 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q184 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.negSucc 9999) (Int.ofNat 10000) rfl
   have q185 := Oom.fuse_cancel _ _ _ _ _ _ q184 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q186 := Oom.fuse_cancel _ _ _ _ _ _ q185 q170 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q189 := Oom.L c.h
   let q191 := Oom.dot (Int.negSucc 0) q170 Oom.dotZ
   have q192 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q167 * c.h))
   have q194 := fun (q188 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q170 (Oom.dot (Int.ofNat 1) q189 (Oom.dot (Int.ofNat 1) (Oom.L q167) Oom.dotZ))))) (q190 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU q191)) => And.left q192 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q170 _ _ _ (@Oom.Order.step _ _ _ q189 _ _ rfl) rfl) q188) q190
   have q195 := Oom.fuse_right _ _ _ _ _ _ q7 q6 (Int.ofNat 10000) (Int.negSucc 9999) rfl
   have q196 := Oom.fuse_right _ _ _ _ _ _ q195 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q197 := Oom.fuse_left _ _ _ _ _ _ q196 (Oom.L q167) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q198 := Oom.fuse_left _ _ _ _ _ _ q197 q189 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q199 := Oom.fuse_cancel _ _ _ _ _ _ q198 q170 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q200 := Oom.fuse_both _ _ _ _ _ _ q199 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q201 := Oom.fuse_left _ _ _ _ _ _ q184 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q202 := Oom.fuse_left _ _ _ _ _ _ q201 (Oom.L q167) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 q189 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q205 := Oom.fuse_cancel _ _ _ _ _ _ q20 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q206 := Oom.fuse_cancel _ _ _ _ _ _ q205 (Oom.L q167) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q207 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q208 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q167) (Oom.dot (Int.ofNat 1) q12 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q167))
   have q209 := Oom.fuse_pos _ _ _ _ _ _ q207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q208
   have q210 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.h_eq c))
   have q211 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
   have q212 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
   have q213 := Oom.fuse_right _ _ _ _ _ _ q212 q6 (Int.ofNat 10000) (Int.negSucc 0) rfl
   let q214 := Oom.L c.p
   have q215 := Oom.fuse_left _ _ _ _ _ _ q213 q214 (Int.ofNat 10000) (Int.ofNat 1) rfl
   let q216 := Oom.L (c.p ^ shield 10000)
   have q217 := Oom.fuse_cancel _ _ _ _ _ _ q215 q216 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q219 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
   have q220 := Oom.fuse_right _ _ _ _ _ _ q7 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q221 := Oom.fuse_left _ _ _ _ _ _ q220 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q222 := Oom.fuse_cancel _ _ _ _ _ _ q221 q214 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q223 := Oom.fuse_both _ _ _ _ _ _ q222 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q224 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q225 := Oom.fuse_cancel _ _ _ _ _ _ q224 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q226 := Oom.fuse_both _ _ _ _ _ _ q225 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q227 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
   have q228 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q6 Oom.dotZ)) :) q227
   have q229 := Oom.fuse_pos _ _ _ _ _ _ q226 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q228
   have q230 := Oom.fuse_neg _ _ _ _ _ _ q223 rfl rfl rfl false false q229
   have q231 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q214 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _ q219 q230
   have q232 := Oom.fuse_cancel _ _ _ _ _ _ q224 q214 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q234 := Oom.fuse_pos _ _ _ _ _ _ q233 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q231)
   have q235 := Oom.fuse_neg _ _ _ _ _ _ q218 rfl rfl rfl false false q234
   have q236 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
   have q237 := Oom.fuse_right _ _ _ _ _ _ q236 q9 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
   have q238 := Oom.fuse_cancel _ _ _ _ _ _ q237 q6 (Int.negSucc 9999) (Int.ofNat 1) rfl
   have q239 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   let q241 := Oom.V (shield 1000000000000000000 * c.dS)
   have q243 := fun (q240 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.negSucc 0) q241 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q241 q9 _ _ rfl) q240)
   have q244 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
   have q245 := Oom.fuse_left _ _ _ _ _ _ q244 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q246 := Oom.fuse_cancel _ _ _ _ _ _ q245 q241 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q247 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q248 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q247
   let q250 := Oom.V (shield 1000000000000000000 * c.R)
   have q252 := fun (q249 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q250 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q250 _ _ _ rfl) q249)
   let q254 := Oom.V (shield 1000000000000000000 * c.R0)
   have q256 := fun (q253 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q254 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q254 _ _ _ rfl) q253)
   have q257 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
   let q260 := Oom.V (shield 1000000000000000000 * c.M)
   have q262 := fun (q259 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q260 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q260 _ _ _ rfl) q259)
   have q263 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q264 := Oom.fuse_both _ _ _ _ _ _ q263 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
   have q267 := fun (q265 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q265)
   have q268 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
   have q269 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q268)
   have q270 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
   have q272 := Oom.fuse_pos _ _ _ _ _ _ q271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q269
   have q273 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q274 := Oom.fuse_cancel _ _ _ _ _ _ q273 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q275 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
   have q276 := Oom.fuse_neg _ _ _ _ _ _ q275 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q272
   have q277 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q267 q276)
   have q278 := Oom.fuse_pos _ _ _ _ _ _ q264 rfl rfl rfl true _ Oom.miss_zero q277
   have q279 := Oom.fuse_left _ _ _ _ _ _ q244 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q280 := Oom.fuse_cancel _ _ _ _ _ _ q279 q260 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q281 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
   have q282 := Oom.fuse_both _ _ _ _ _ _ q280 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q281
   have q283 := Oom.fuse_neg _ _ _ _ _ _ q282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q278
   have q284 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q260 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (@shield_eq _)) q283
   have q285 := Oom.fuse_cancel _ _ _ _ _ _ q20 q260 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q286 := Oom.fuse_both _ _ _ _ _ _ q285 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
   have q287 := Oom.fuse_pos _ _ _ _ _ _ q286 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q284)
   have q288 := Oom.fuse_left _ _ _ _ _ _ q7 q260 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q289 := Oom.fuse_cancel _ _ _ _ _ _ q288 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q290 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q281
   have q291 := Oom.fuse_neg _ _ _ _ _ _ q290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q287
   have q292 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q262 q291)
   have q293 := Oom.fuse_pos _ _ _ _ _ _ q258 rfl rfl rfl true _ Oom.miss_zero q292
   have q294 := Oom.fuse_left _ _ _ _ _ _ q244 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q295 := Oom.fuse_cancel _ _ _ _ _ _ q294 q254 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q296 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
   have q297 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q296
   have q298 := Oom.fuse_neg _ _ _ _ _ _ q297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q293
   have q299 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q254 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (@shield_eq _)) q298
   have q300 := Oom.fuse_cancel _ _ _ _ _ _ q20 q254 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q301 := Oom.fuse_both _ _ _ _ _ _ q300 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
   have q302 := Oom.fuse_pos _ _ _ _ _ _ q301 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q299)
   have q303 := Oom.fuse_left _ _ _ _ _ _ q7 q254 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q304 := Oom.fuse_cancel _ _ _ _ _ _ q303 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q296
   have q306 := Oom.fuse_neg _ _ _ _ _ _ q305 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q302
   have q307 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q256 q306)
   have q308 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q309 := Oom.fuse_both _ _ _ _ _ _ q308 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
   have q310 := Oom.fuse_pos _ _ _ _ _ _ q309 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q307
   have q311 := Oom.fuse_left _ _ _ _ _ _ q244 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q312 := Oom.fuse_cancel _ _ _ _ _ _ q311 q250 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q313 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
   have q314 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q313
   have q315 := Oom.fuse_neg _ _ _ _ _ _ q314 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q310
   have q316 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q250 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (@shield_eq _)) q315
   have q317 := Oom.fuse_cancel _ _ _ _ _ _ q20 q250 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 0) rfl
   have q319 := Oom.fuse_pos _ _ _ _ _ _ q318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q316)
   have q320 := Oom.fuse_left _ _ _ _ _ _ q7 q250 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q321 := Oom.fuse_cancel _ _ _ _ _ _ q320 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q322 := Oom.fuse_both _ _ _ _ _ _ q321 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q313
   have q323 := Oom.fuse_neg _ _ _ _ _ _ q322 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q319
   have q324 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q252 q323)
   have q325 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q326 := Oom.fuse_both _ _ _ _ _ _ q325 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 0) rfl
   have q327 := Oom.fuse_pos _ _ _ _ _ _ q326 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q324
   have q328 := Oom.fuse_neg _ _ _ _ _ _ q248 rfl rfl rfl false false q327
   have q329 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q241 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (@shield_eq _)) q328
   have q330 := Oom.fuse_cancel _ _ _ _ _ _ q20 q241 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q331 := Oom.fuse_both _ _ _ _ _ _ q330 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
   have q332 := Oom.fuse_pos _ _ _ _ _ _ q331 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q329)
   have q333 := Oom.fuse_left _ _ _ _ _ _ q7 q241 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q334 := Oom.fuse_cancel _ _ _ _ _ _ q333 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q335 := Oom.fuse_both _ _ _ _ _ _ q334 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q247
   have q336 := Oom.fuse_neg _ _ _ _ _ _ q335 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q332
   have q337 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q243 q336)
   have q338 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q339 := Oom.fuse_cancel _ _ _ _ _ _ q338 q9 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q340 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q341 := Oom.fuse_both _ _ _ _ _ _ q339 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q340
   have q342 := Oom.fuse_pos _ _ _ _ _ _ q341 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q337
   have q345 := fun (q343 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q6 _ _ rfl) q343)
   have q346 := Oom.fuse_right _ _ _ _ _ _ q7 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q347 := Oom.fuse_left _ _ _ _ _ _ q346 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q348 := Oom.fuse_cancel _ _ _ _ _ _ q347 q6 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q349 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q350 := Oom.fuse_cancel _ _ _ _ _ _ q20 q9 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q351 := Oom.fuse_cancel _ _ _ _ _ _ q350 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q352 := Oom.fuse_both _ _ _ _ _ _ q351 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q353 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q9 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q354 := Oom.fuse_pos _ _ _ _ _ _ q352 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q353
   have q355 := Oom.fuse_neg _ _ _ _ _ _ q349 rfl rfl rfl false false q354
   have q356 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q345 q355)
   have q357 := Oom.fuse_pos _ _ _ _ _ _ q239 rfl rfl rfl true _ q342 q356
   have q358 := Oom.fuse_cancel _ _ _ _ _ _ q195 q216 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q359 := Oom.fuse_both _ _ _ _ _ _ q358 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q360 := Oom.fuse_neg _ _ _ _ _ _ q359 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q357
   let q361 := Oom.dot (Int.negSucc 0) q216 Oom.dotZ
   have q362 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q216 (Oom.dot (Int.ofNat 10000) q214 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q361)) _ q211 q235 q360
   have q363 := Oom.fuse_cancel _ _ _ _ _ _ q184 q216 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q365 := Oom.fuse_pos _ _ _ _ _ _ q364 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q362)
   have q366 := Oom.fuse_left _ _ _ _ _ _ q195 q216 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q367 := Oom.fuse_cancel _ _ _ _ _ _ q366 q189 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q368 := Oom.fuse_both _ _ _ _ _ _ q367 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q369 := Oom.fuse_neg _ _ _ _ _ _ q368 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q365
   have q370 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q189 (Oom.dot (Int.ofNat 1) q216 Oom.dotZ)))) _ q210 q369
   have q371 := Oom.fuse_pos _ _ _ _ _ _ q204 rfl rfl rfl true _ q209 (Oom.FM.Forward.toHolds _ _ q370)
   have q372 := Oom.fuse_neg _ _ _ _ _ _ q200 rfl rfl rfl false false q371
   have q373 := Oom.fuse_left _ _ _ _ _ _ q20 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
   have q374 := Oom.fuse_right _ _ _ _ _ _ q373 q93 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
   have q375 := Oom.fuse_cancel _ _ _ _ _ _ q374 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q376 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q377 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
   have q378 := Oom.fuse_left _ _ _ _ _ _ q377 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
   have q379 := Oom.fuse_right _ _ _ _ _ _ q378 q96 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
   have q380 := Oom.fuse_cancel _ _ _ _ _ _ q379 q93 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
   have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q382 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
   have q383 := Oom.fuse_both _ _ _ _ _ _ q382 q6 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
   have q384 := Oom.fuse_cancel _ _ _ _ _ _ q383 q96 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q385 := Oom.fuse_both _ _ _ _ _ _ q384 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q386 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
   have q387 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999)
   have q388 := Oom.fuse_right _ _ _ _ _ _ q386 q9 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q387
   have q389 := Oom.fuse_cancel _ _ _ _ _ _ q388 q6 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q390 := Oom.fuse_both _ _ _ _ _ _ q389 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q391 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000)
     (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q392 := Oom.fuse_cancel _ _ _ _ _ _ q391 q9 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q393 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q394 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q393
   have q395 := Oom.fuse_pos _ _ _ _ _ _ q394 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q337
   have q396 := Oom.fuse_pos _ _ _ _ _ _ q390 rfl rfl rfl true _ q395 q356
   have q399 := fun (q397 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q96 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q96 _ _ rfl) q397)
   have q400 := Oom.fuse_right _ _ _ _ _ _ q7 q6 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q401 := Oom.fuse_left _ _ _ _ _ _ q400 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q402 := Oom.fuse_cancel _ _ _ _ _ _ q401 q96 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q403 := Oom.fuse_both _ _ _ _ _ _ q402 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q404 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q405 := Oom.fuse_cancel _ _ _ _ _ _ q404 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q406 := Oom.fuse_both _ _ _ _ _ _ q405 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q407 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q6 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q408 := Oom.fuse_pos _ _ _ _ _ _ q406 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q407
   have q409 := Oom.fuse_neg _ _ _ _ _ _ q403 rfl rfl rfl false false q408
   have q410 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q399 q409)
   have q411 := Oom.fuse_pos _ _ _ _ _ _ q385 rfl rfl rfl true _ q396 q410
   have q414 := fun (q412 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q93 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dJ)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q93 _ _ rfl) q412)
   have q415 := Oom.fuse_right _ _ _ _ _ _ q7 q96 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q416 := Oom.fuse_left _ _ _ _ _ _ q415 (Oom.V (shield 1000000000000000000 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q417 := Oom.fuse_cancel _ _ _ _ _ _ q416 q93 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q419 := Oom.fuse_cancel _ _ _ _ _ _ q20 q96 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q420 := Oom.fuse_cancel _ _ _ _ _ _ q419 (Oom.V (shield 1000000000000000000 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q421 := Oom.fuse_both _ _ _ _ _ _ q420 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q422 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dJ)) (Oom.dot (Int.negSucc 999999999999999999) q96 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q423 := Oom.fuse_pos _ _ _ _ _ _ q421 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q422
   have q424 := Oom.fuse_neg _ _ _ _ _ _ q418 rfl rfl rfl false false q423
   have q425 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q414 q424)
   have q426 := Oom.fuse_pos _ _ _ _ _ _ q381 rfl rfl rfl true _ q411 q425
   have q429 := fun (q427 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dT)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.h_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q12 _ _ rfl) q427)
   have q430 := Oom.fuse_right _ _ _ _ _ _ q7 q93 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q431 := Oom.fuse_left _ _ _ _ _ _ q430 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q432 := Oom.fuse_cancel _ _ _ _ _ _ q431 q12 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q433 := Oom.fuse_both _ _ _ _ _ _ q432 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q434 := Oom.fuse_cancel _ _ _ _ _ _ q20 q93 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q435 := Oom.fuse_cancel _ _ _ _ _ _ q434 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q436 := Oom.fuse_both _ _ _ _ _ _ q435 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q437 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dT)) (Oom.dot (Int.negSucc 999999999999999999) q93 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q438 := Oom.fuse_pos _ _ _ _ _ _ q436 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q437
   have q439 := Oom.fuse_neg _ _ _ _ _ _ q433 rfl rfl rfl false false q438
   have q440 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q429 q439)
   have q441 := Oom.fuse_pos _ _ _ _ _ _ q376 rfl rfl rfl true _ q426 q440
   have q442 := Oom.fuse_cancel _ _ _ _ _ _ q196 q170 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q443 := Oom.fuse_both _ _ _ _ _ _ q442 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q444 := Oom.fuse_neg _ _ _ _ _ _ q443 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q441
   have q445 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q194 q372 q444)
   have q446 := Oom.fuse_pos _ _ _ _ _ _ q187 rfl rfl rfl true _ Oom.miss_zero q445
   have q447 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
   have q448 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
   have q449 := Oom.fuse_right _ _ _ _ _ _ q448 q9 (Int.negSucc 3) (Int.ofNat 1) rfl
   have q450 := Oom.fuse_left _ _ _ _ _ _ q449 (Oom.L c.s) (Int.negSucc 3) (Int.negSucc 0) rfl
   have q451 := Oom.fuse_cancel _ _ _ _ _ _ q450 q169 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q452 := Oom.fuse_both _ _ _ _ _ _ q451 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q455 := fun (q453 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.s) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
     (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q453)
   have q456 := Oom.fuse_right _ _ _ _ _ _ q7 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q457 := Oom.fuse_left _ _ _ _ _ _ q456 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q458 := Oom.fuse_cancel _ _ _ _ _ _ q457 (Oom.L c.s) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q459 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q460 := Oom.fuse_cancel _ _ _ _ _ _ q20 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q461 := Oom.fuse_cancel _ _ _ _ _ _ q460 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q462 := Oom.fuse_both _ _ _ _ _ _ q461 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q463 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
   have q464 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) q9 Oom.dotZ)) :) q463
   have q465 := Oom.fuse_pos _ _ _ _ _ _ q462 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q464
   have q466 := Oom.fuse_neg _ _ _ _ _ _ q459 rfl rfl rfl false false q465
   have q467 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q455 q466)
   have q468 := Oom.fuse_cancel _ _ _ _ _ _ q460 (Oom.L c.s) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q469 := Oom.fuse_both _ _ _ _ _ _ q468 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q470 := Oom.fuse_pos _ _ _ _ _ _ q469 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q467
   have q471 := Oom.fuse_neg _ _ _ _ _ _ q452 rfl rfl rfl false false q470
   have q472 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q169 (Oom.dot (Int.negSucc 3) (Oom.L c.s) Oom.dotZ)))) _ q447 q471
   have q473 := Oom.fuse_pos _ _ _ _ _ _ q183 rfl rfl rfl true _ q446 (Oom.FM.Forward.toHolds _ _ q472)
   have q474 := Oom.fuse_neg _ _ _ _ _ _ q178 rfl rfl rfl false false q473
   have q475 := Oom.fuse_left _ _ _ _ _ _ q94 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
   have q476 := Oom.fuse_right _ _ _ _ _ _ q475 q93 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
   have q477 := Oom.fuse_cancel _ _ _ _ _ _ q476 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q478 := Oom.fuse_both _ _ _ _ _ _ q477 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q479 := Oom.fuse_left _ _ _ _ _ _ q377 q9 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q480 := Oom.fuse_left _ _ _ _ _ _ q479 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
   have q481 := Oom.fuse_right _ _ _ _ _ _ q480 q96 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
   have q482 := Oom.fuse_cancel _ _ _ _ _ _ q481 q93 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q483 := Oom.fuse_both _ _ _ _ _ _ q482 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q484 := Oom.fuse_left _ _ _ _ _ _ q382 q9 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q485 := Oom.fuse_both _ _ _ _ _ _ q484 q6 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
   have q486 := Oom.fuse_cancel _ _ _ _ _ _ q485 q96 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q487 := Oom.fuse_both _ _ _ _ _ _ q486 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q488 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996)
     (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q489 := Oom.fuse_cancel _ _ _ _ _ _ q488 q9 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q490 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q491 := Oom.fuse_both _ _ _ _ _ _ q489 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q490
   have q492 := Oom.fuse_pos _ _ _ _ _ _ q491 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q337
   have q493 := Oom.fuse_both _ _ _ _ _ _ q386 q9 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
   have q494 := Oom.fuse_cancel _ _ _ _ _ _ q493 q6 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q495 := Oom.fuse_both _ _ _ _ _ _ q494 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q496 := Oom.fuse_pos _ _ _ _ _ _ q495 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q492 q356
   have q497 := Oom.fuse_pos _ _ _ _ _ _ q487 rfl rfl rfl true _ q496 q410
   have q498 := Oom.fuse_pos _ _ _ _ _ _ q483 rfl rfl rfl true _ q497 q425
   have q499 := Oom.fuse_pos _ _ _ _ _ _ q478 rfl rfl rfl true _ q498 q440
   have q500 := Oom.fuse_cancel _ _ _ _ _ _ q73 q168 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q501 := Oom.fuse_both _ _ _ _ _ _ q500 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q502 := Oom.fuse_neg _ _ _ _ _ _ q501 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q499
   have q503 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q174 q474 q502)
   have q504 := Oom.fuse_cancel _ _ _ _ _ _ q79 q168 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q505 := Oom.fuse_both _ _ _ _ _ _ q504 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q506 := Oom.fuse_pos _ _ _ _ _ _ q505 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q503
   have q507 := Oom.fuse_left _ _ _ _ _ _ q73 q168 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q508 := Oom.fuse_cancel _ _ _ _ _ _ q507 q151 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q509 := Oom.fuse_both _ _ _ _ _ _ q508 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q510 := Oom.fuse_neg _ _ _ _ _ _ q509 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q506
   have q511 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q151 (Oom.dot (Int.ofNat 1) q168 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Scale.P_eq c))) q510
   have q512 := Oom.fuse_cancel _ _ _ _ _ _ q79 q151 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q513 := Oom.fuse_both _ _ _ _ _ _ q512 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q514 := Oom.fuse_pos _ _ _ _ _ _ q513 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q511)
   let q516 := Oom.L (c.H / c.p ^ 20)
   let q517 := Oom.dot (Int.negSucc 0) q516 Oom.dotZ
   have q519 := fun (q515 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q150 q517))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.q_eq c))) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q516 q150 _ q517 rfl) q515)
   have q520 := Oom.fuse_right _ _ _ _ _ _ q7 q6 (Int.ofNat 20) (Int.negSucc 19) rfl
   have q521 := Oom.fuse_right _ _ _ _ _ _ q520 q96 (Int.negSucc 9) (Int.ofNat 10) rfl
   have q522 := Oom.fuse_left _ _ _ _ _ _ q521 q516 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q523 := Oom.fuse_cancel _ _ _ _ _ _ q522 q150 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q524 := Oom.fuse_both _ _ _ _ _ _ q523 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q525 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.negSucc 19) (Int.ofNat 20) rfl
   have q526 := Oom.fuse_cancel _ _ _ _ _ _ q525 q96 (Int.ofNat 10) (Int.negSucc 9) rfl
   have q527 := Oom.fuse_cancel _ _ _ _ _ _ q526 q516 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q528 := Oom.fuse_both _ _ _ _ _ _ q527 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q530 := Oom.L (c.p ^ 20)
   let q532 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q530 Oom.dotZ)
   have q533 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
   have q534 := Oom.binary_eq _ _ (Scale.H_eq c) (Binary.pow c.dH q533)
   have q535 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q533)
   have q537 := fun (q529 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q516 (Oom.dot (Int.ofNat 1) q530 (Oom.dot (Int.negSucc 0) (Oom.L c.H) Oom.dotZ))))) (q531 : Oom.Miss false q532) =>
     Oom.Laws.L_div_exact _ _ _ rfl q534 (Binary.pow 20 q535) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q516 _ _ _ (@Oom.Order.step _ _ _ q530 _ _ rfl) rfl) q529) q531
   have q538 := Oom.fuse_left _ _ _ _ _ _ q521 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q539 := Oom.fuse_left _ _ _ _ _ _ q538 q530 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q540 := Oom.fuse_cancel _ _ _ _ _ _ q539 q516 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q541 := Oom.fuse_both _ _ _ _ _ _ q540 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q542 := Oom.fuse_left _ _ _ _ _ _ q525 q96 (Int.ofNat 10) (Int.ofNat 10) rfl
   have q543 := Oom.fuse_left _ _ _ _ _ _ q542 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q544 := Oom.fuse_cancel _ _ _ _ _ _ q543 q530 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q545 := Oom.fuse_both _ _ _ _ _ _ q544 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q547 := Oom.L (2 ^ c.dH)
   have q549 := fun (q546 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) q547 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.H_eq c)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q547 _ _ _ rfl) q546)
   have q550 := Oom.fuse_right _ _ _ _ _ _ q7 q96 (Int.negSucc 9) (Int.ofNat 10) rfl
   have q551 := Oom.fuse_left _ _ _ _ _ _ q550 q547 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q552 := Oom.fuse_cancel _ _ _ _ _ _ q551 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q553 := Oom.fuse_both _ _ _ _ _ _ q552 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q554 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH :))
   have q557 := fun (q555 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dH) (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.dH_eq c)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q555)
   have q558 := Oom.fuse_cancel _ _ _ _ _ _ q20 q96 (Int.ofNat 10) (Int.negSucc 9) rfl
   have q559 := Oom.fuse_cancel _ _ _ _ _ _ q558 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q560 := Oom.fuse_both _ _ _ _ _ _ q559 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q561 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
   have q562 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (10 * c.dJ)) (Oom.dot (Int.negSucc 9) q96 Oom.dotZ))) q561
   have q563 := Oom.fuse_pos _ _ _ _ _ _ q560 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q562
   have q564 := Oom.fuse_left _ _ _ _ _ _ q550 (Oom.V (10 * c.dJ)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q565 := Oom.fuse_cancel _ _ _ _ _ _ q564 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q566 := Oom.fuse_both _ _ _ _ _ _ q565 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q567 := Oom.fuse_neg _ _ _ _ _ _ q566 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q563
   have q568 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q557 q567)
   have q569 := Oom.fuse_cancel _ _ _ _ _ _ q558 (Oom.V c.dH) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q570 := Oom.fuse_both _ _ _ _ _ _ q569 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q571 := Oom.fuse_pos _ _ _ _ _ _ q570 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q568
   have q572 := Oom.fuse_left _ _ _ _ _ _ q550 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q573 := Oom.fuse_cancel _ _ _ _ _ _ q572 q547 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q574 := Oom.fuse_both _ _ _ _ _ _ q573 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q575 := Oom.fuse_neg _ _ _ _ _ _ q574 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q571
   have q576 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q547 (Oom.dot (Int.negSucc 0) (Oom.V c.dH) Oom.dotZ)))) _ q554 q575
   have q577 := Oom.fuse_cancel _ _ _ _ _ _ q558 q547 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q578 := Oom.fuse_both _ _ _ _ _ _ q577 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q579 := Oom.fuse_pos _ _ _ _ _ _ q578 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q576)
   have q580 := Oom.fuse_neg _ _ _ _ _ _ q553 rfl rfl rfl false false q579
   have q581 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q549 q580)
   have q582 := Oom.fuse_cancel _ _ _ _ _ _ q558 (Oom.L c.H) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q583 := Oom.fuse_both _ _ _ _ _ _ q582 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q584 := Oom.fuse_pos _ _ _ _ _ _ q583 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q581
   have q585 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ 20 :)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
   have q586 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20)
   have q587 := Oom.fuse_right _ _ _ _ _ _ q586 q6 (Int.ofNat 20) (Int.negSucc 0) rfl
   have q588 := Oom.fuse_left _ _ _ _ _ _ q587 q214 (Int.ofNat 20) (Int.ofNat 1) rfl
   have q589 := Oom.fuse_cancel _ _ _ _ _ _ q588 q530 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q590 := Oom.fuse_both _ _ _ _ _ _ q589 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q591 := Oom.fuse_neg _ _ _ _ _ _ q590 rfl rfl rfl false false q234
   have q592 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20) (Int.ofNat 1)
   have q593 := Oom.fuse_right _ _ _ _ _ _ q592 q9 (Int.negSucc 999999999999999999) (Int.negSucc 19999999999999999999) rfl
   have q594 := Oom.fuse_cancel _ _ _ _ _ _ q593 q6 (Int.negSucc 19) (Int.ofNat 1) rfl
   have q595 := Oom.fuse_both _ _ _ _ _ _ q594 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q596 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q597 := Oom.fuse_cancel _ _ _ _ _ _ q596 q9 (Int.negSucc 19999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q598 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q599 := Oom.fuse_both _ _ _ _ _ _ q597 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q598
   have q600 := Oom.fuse_pos _ _ _ _ _ _ q599 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q337
   have q601 := Oom.fuse_pos _ _ _ _ _ _ q595 rfl rfl rfl true _ q600 q356
   have q602 := Oom.fuse_cancel _ _ _ _ _ _ q520 q530 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q603 := Oom.fuse_both _ _ _ _ _ _ q602 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q604 := Oom.fuse_neg _ _ _ _ _ _ q603 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q601
   have q605 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q530 (Oom.dot (Int.ofNat 20) q214 Oom.dotZ)))) (Oom.Miss false q532) _ q585 q591 q604
   have q606 := Oom.fuse_pos _ _ _ _ _ _ q545 rfl rfl rfl true _ q584 (Oom.FM.Forward.toHolds _ _ q605)
   have q607 := Oom.fuse_neg _ _ _ _ _ _ q541 rfl rfl rfl false false q606
   have q608 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ 20 :)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
   have q609 := Oom.fuse_right _ _ _ _ _ _ q586 q6 (Int.negSucc 19) (Int.ofNat 1) rfl
   have q610 := Oom.fuse_left _ _ _ _ _ _ q609 q214 (Int.negSucc 19) (Int.negSucc 0) rfl
   have q611 := Oom.fuse_cancel _ _ _ _ _ _ q610 q530 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q612 := Oom.fuse_both _ _ _ _ _ _ q611 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q615 := fun (q613 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q214 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q214 _ _ rfl) q613)
   have q616 := Oom.fuse_right _ _ _ _ _ _ q7 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q617 := Oom.fuse_left _ _ _ _ _ _ q616 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q618 := Oom.fuse_cancel _ _ _ _ _ _ q617 q214 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q619 := Oom.fuse_both _ _ _ _ _ _ q618 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q620 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q621 := Oom.fuse_cancel _ _ _ _ _ _ q620 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q622 := Oom.fuse_both _ _ _ _ _ _ q621 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q623 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
   have q624 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q6 Oom.dotZ)) :) q623
   have q625 := Oom.fuse_pos _ _ _ _ _ _ q622 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q624
   have q626 := Oom.fuse_neg _ _ _ _ _ _ q619 rfl rfl rfl false false q625
   have q627 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q615 q626)
   have q628 := Oom.fuse_cancel _ _ _ _ _ _ q620 q214 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q629 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q630 := Oom.fuse_pos _ _ _ _ _ _ q629 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q627
   have q631 := Oom.fuse_neg _ _ _ _ _ _ q612 rfl rfl rfl false false q630
   have q632 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q530 (Oom.dot (Int.negSucc 19) q214 Oom.dotZ)))) _ q608 q631
   have q633 := Oom.fuse_right _ _ _ _ _ _ q20 q6 (Int.negSucc 19) (Int.negSucc 19) rfl
   have q634 := Oom.fuse_cancel _ _ _ _ _ _ q633 q530 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q635 := Oom.fuse_both _ _ _ _ _ _ q634 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q636 := Oom.fuse_pos _ _ _ _ _ _ q595 rfl rfl rfl false _ (@Oom.fuse_pos _ _ _ _ _ _ q599 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.miss_neg _ _ (@Eq.refl Bool true)) q337) q356
   have q637 := Oom.fuse_pos _ _ _ _ _ _ q635 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q636 (Oom.FM.Forward.toHolds _ _ q632)
   let q638 := Oom.dot (Int.negSucc 9) q96 (Oom.dot (Int.ofNat 20) q6 Oom.dotZ)
   have q639 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q516 q638))) _ q637
   have q640 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q537 q607 q639)
   have q641 := Oom.fuse_pos _ _ _ _ _ _ q528 rfl rfl rfl true _ Oom.miss_zero q640
   have q642 := Oom.fuse_neg _ _ _ _ _ _ q524 rfl rfl rfl false false q641
   have q643 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q519 q642)
   have q644 := Oom.fuse_pos _ _ _ _ _ _ q165 rfl rfl rfl true _ q514 q643
   have q645 := Oom.fuse_neg _ _ _ _ _ _ q159 rfl rfl rfl false false q644
   have q646 := Oom.fuse_left _ _ _ _ _ _ q94 q6 (Int.negSucc 10019) (Int.negSucc 10019) rfl
   have q647 := Oom.fuse_left _ _ _ _ _ _ q646 q96 (Int.ofNat 10) (Int.ofNat 10) rfl
   have q648 := Oom.fuse_right _ _ _ _ _ _ q647 q93 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
   have q649 := Oom.fuse_cancel _ _ _ _ _ _ q648 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q650 := Oom.fuse_both _ _ _ _ _ _ q649 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q651 := Oom.fuse_left _ _ _ _ _ _ q479 q6 (Int.negSucc 10019) (Int.negSucc 10019) rfl
   have q652 := Oom.fuse_both _ _ _ _ _ _ q651 q96 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999989) rfl
   have q653 := Oom.fuse_cancel _ _ _ _ _ _ q652 q93 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q654 := Oom.fuse_both _ _ _ _ _ _ q653 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q655 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999990) (Int.ofNat 1)
   have q656 := Oom.fuse_left _ _ _ _ _ _ q655 q9 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q657 := Oom.fuse_both _ _ _ _ _ _ q656 q6 (Int.negSucc 10019) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999990000000000000010019) rfl
   have q658 := Oom.fuse_cancel _ _ _ _ _ _ q657 q96 (Int.negSucc 999999999999999999999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q659 := Oom.fuse_both _ _ _ _ _ _ q658 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q660 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999990000000000000010020) (Int.ofNat 1)
   have q661 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999990000000000000010019999999999999999995)
   have q662 := Oom.fuse_both _ _ _ _ _ _ q660 q9 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999990000000000000010019999999999999999995) q661
   have q663 := Oom.fuse_cancel _ _ _ _ _ _ q662 q6 (Int.negSucc 999999999999999999999999999999999990000000000000010019) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q664 := Oom.fuse_both _ _ _ _ _ _ q663 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q665 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999990000000000000010019999999999999999996)
     (Int.ofNat 999999999999999999999999999999999990000000000000010019999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q666 := Oom.fuse_cancel _ _ _ _ _ _ q665 q9 (Int.negSucc 999999999999999999999999999999999990000000000000010019999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q667 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999990000000000000010019999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q668 := Oom.fuse_both _ _ _ _ _ _ q666 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q667
   have q669 := Oom.fuse_pos _ _ _ _ _ _ q668 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q337
   have q670 := Oom.fuse_pos _ _ _ _ _ _ q664 rfl rfl rfl true _ q669 q356
   have q671 := Oom.fuse_pos _ _ _ _ _ _ q659 rfl rfl rfl true _ q670 q410
   have q672 := Oom.fuse_pos _ _ _ _ _ _ q654 rfl rfl rfl true _ q671 q425
   have q673 := Oom.fuse_pos _ _ _ _ _ _ q650 rfl rfl rfl true _ q672 q440
   have q674 := Oom.fuse_cancel _ _ _ _ _ _ q155 q119 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q675 := Oom.fuse_both _ _ _ _ _ _ q674 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q676 := Oom.fuse_neg _ _ _ _ _ _ q675 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q673
   have q677 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q154 q645 q676)
   have q678 := Oom.fuse_pos _ _ _ _ _ _ q130 rfl rfl rfl true _ q148 q677
   have q679 := Oom.fuse_neg _ _ _ _ _ _ q125 rfl rfl rfl false false q678
   have q680 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999) (Int.ofNat 1)
   have q681 := Oom.fuse_left _ _ _ _ _ _ q680 q9 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q682 := Oom.fuse_left _ _ _ _ _ _ q681 q6 (Int.negSucc 10019) (Int.negSucc 10019) rfl
   have q683 := Oom.fuse_both _ _ _ _ _ _ q682 q96 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998999999999999999989) rfl
   have q684 := Oom.fuse_cancel _ _ _ _ _ _ q683 q93 (Int.negSucc 999999999999999998) (Int.ofNat 1) rfl
   have q685 := Oom.fuse_both _ _ _ _ _ _ q684 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q686 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999998999999999999999990) (Int.ofNat 1)
   have q687 := Oom.fuse_left _ _ _ _ _ _ q686 q9 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q688 := Oom.fuse_both _ _ _ _ _ _ q687 q6 (Int.negSucc 10019) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998999999999999999990000000000000010019) rfl
   have q689 := Oom.fuse_cancel _ _ _ _ _ _ q688 q96 (Int.negSucc 999999999999999998999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q690 := Oom.fuse_both _ _ _ _ _ _ q689 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q691 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999998999999999999999990000000000000010020) (Int.ofNat 1)
   have q692 := @Eq.refl ℤ (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995)
   have q693 := Oom.fuse_both _ _ _ _ _ _ q691 q9 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995) q692
   have q694 := Oom.fuse_cancel _ _ _ _ _ _ q693 q6 (Int.negSucc 999999999999999998999999999999999990000000000000010019) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q695 := Oom.fuse_both _ _ _ _ _ _ q694 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q696 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999998999999999999999990000000000000010019999999999999999996)
     (Int.ofNat 999999999999999998999999999999999990000000000000010019999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q697 := Oom.fuse_cancel _ _ _ _ _ _ q696 q9 (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q698 := @Eq.refl ℤ (Int.negSucc 999999999999999998999999999999999990000000000000010019999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q699 := Oom.fuse_both _ _ _ _ _ _ q697 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q698
   have q700 := Oom.fuse_pos _ _ _ _ _ _ q699 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q337
   have q701 := Oom.fuse_pos _ _ _ _ _ _ q695 rfl rfl rfl true _ q700 q356
   have q702 := Oom.fuse_pos _ _ _ _ _ _ q690 rfl rfl rfl true _ q701 q410
   have q703 := Oom.fuse_pos _ _ _ _ _ _ q685 rfl rfl rfl true _ q702 q425
   have q704 := Oom.fuse_both _ _ _ _ _ _ q647 q93 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998) rfl
   have q705 := Oom.fuse_cancel _ _ _ _ _ _ q704 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q706 := Oom.fuse_both _ _ _ _ _ _ q705 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q707 := Oom.fuse_pos _ _ _ _ _ _ q706 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q703 q440
   have q708 := Oom.fuse_cancel _ _ _ _ _ _ q113 q114 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q709 := Oom.fuse_both _ _ _ _ _ _ q708 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q710 := Oom.fuse_neg _ _ _ _ _ _ q709 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q707
   let q711 := Oom.dot (Int.negSucc 0) q120 Oom.dotZ
   let q712 := Oom.dot (Int.negSucc 0) q114 Oom.dotZ
   have q713 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q114 (Oom.dot (Int.ofNat 1) q119 q711)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q712)) _ q118 q679 q710
   have q714 := Oom.fuse_cancel _ _ _ _ _ _ q106 q114 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q715 := Oom.fuse_both _ _ _ _ _ _ q714 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q716 := Oom.fuse_pos _ _ _ _ _ _ q715 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q713)
   have q717 := Oom.fuse_neg _ _ _ _ _ _ q117 rfl rfl rfl false false q716
   have q718 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q84 (Oom.dot (Int.ofNat 1) q114 Oom.dotZ)))) _ q109 q717
   have q719 := Oom.fuse_pos _ _ _ _ _ _ q108 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q718)
   have q720 := Oom.eq_le _ _ (Nat.card_prod (Fin c.T) (Fin c.q))
   let q721 := Oom.L (Nat.card (Fin c.T) * Nat.card (Fin c.q))
   have q722 := Oom.fuse_right _ _ _ _ _ _ q7 q6 (Int.negSucc 19) (Int.ofNat 20) rfl
   have q723 := Oom.fuse_right _ _ _ _ _ _ q722 q96 (Int.ofNat 10) (Int.negSucc 9) rfl
   have q724 := Oom.fuse_right _ _ _ _ _ _ q723 q93 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q725 := Oom.fuse_left _ _ _ _ _ _ q724 q721 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q726 := Oom.fuse_cancel _ _ _ _ _ _ q725 q83 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q727 := Oom.fuse_both _ _ _ _ _ _ q726 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q728 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.ofNat 20) (Int.negSucc 19) rfl
   have q729 := Oom.fuse_cancel _ _ _ _ _ _ q728 q96 (Int.negSucc 9) (Int.ofNat 10) rfl
   have q730 := Oom.fuse_cancel _ _ _ _ _ _ q729 q93 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q731 := Oom.fuse_cancel _ _ _ _ _ _ q730 q721 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q732 := Oom.fuse_both _ _ _ _ _ _ q731 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q734 := Oom.L (Nat.card (Fin c.q))
   let q735 := Oom.L (Nat.card (Fin c.T))
   let q737 := Oom.dot (Int.negSucc 0) q721 Oom.dotZ
   have q738 := @Eq.refl ℕ (Nat.card (Fin c.T) * Nat.card (Fin c.q))
   have q740 := fun (q733 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q721 (Oom.dot (Int.ofNat 1) q734 (Oom.dot (Int.ofNat 1) q735 Oom.dotZ))))) (q736 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU q737)) => And.left (Oom.Laws.L_mulRow_up _ _ _ q738) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q721 _ _ _ (@Oom.Order.step _ _ q735 q734 _ _ rfl) rfl) q733) q736
   have q741 := Oom.fuse_left _ _ _ _ _ _ q724 q735 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q742 := Oom.fuse_left _ _ _ _ _ _ q741 q734 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q743 := Oom.fuse_cancel _ _ _ _ _ _ q742 q721 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q744 := Oom.fuse_both _ _ _ _ _ _ q743 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q745 := Oom.fuse_left _ _ _ _ _ _ q729 q93 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q746 := Oom.fuse_left _ _ _ _ _ _ q745 q735 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q747 := Oom.fuse_cancel _ _ _ _ _ _ q746 q734 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q748 := Oom.fuse_both _ _ _ _ _ _ q747 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q749 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin c.T))
   have q750 := Oom.fuse_right _ _ _ _ _ _ q7 q93 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q751 := Oom.fuse_left _ _ _ _ _ _ q750 q120 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q752 := Oom.fuse_cancel _ _ _ _ _ _ q751 q735 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q753 := Oom.fuse_both _ _ _ _ _ _ q752 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q754 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
   have q755 := Oom.fuse_cancel _ _ _ _ _ _ q20 q93 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q756 := Oom.fuse_cancel _ _ _ _ _ _ q755 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q757 := Oom.fuse_both _ _ _ _ _ _ q756 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q758 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dT :))
   have q759 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.ofNat 1) q93 Oom.dotZ)) :) q758
   have q760 := Oom.fuse_pos _ _ _ _ _ _ q757 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q759
   have q761 := Oom.fuse_left _ _ _ _ _ _ q750 (Oom.L (2 ^ c.dT) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q762 := Oom.fuse_cancel _ _ _ _ _ _ q761 q120 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q763 := Oom.fuse_both _ _ _ _ _ _ q762 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q764 := Oom.fuse_neg _ _ _ _ _ _ q763 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q760
   have q765 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q120 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :) _ q754 q764
   have q766 := Oom.fuse_cancel _ _ _ _ _ _ q755 q120 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q767 := Oom.fuse_both _ _ _ _ _ _ q766 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q768 := Oom.fuse_pos _ _ _ _ _ _ q767 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q765)
   have q769 := Oom.fuse_neg _ _ _ _ _ _ q753 rfl rfl rfl false false q768
   have q770 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q735 (Oom.dot (Int.ofNat 1) q120 Oom.dotZ)))) _ q749 q769
   have q771 := Oom.fuse_cancel _ _ _ _ _ _ q755 q735 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q772 := Oom.fuse_both _ _ _ _ _ _ q771 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q773 := Oom.fuse_pos _ _ _ _ _ _ q772 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q770)
   have q774 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin c.q))
   have q775 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.q_eq c))
   have q778 := Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.H / c.p ^ 20 :))
   have q780 := fun (q776 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q516 (Oom.dot (Int.negSucc 0) q530 (Oom.dot (Int.ofNat 1) (Oom.L c.H) Oom.dotZ))))) (q777 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU q517)) => And.left q778 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q516 _ _ _ (@Oom.Order.step _ _ _ q530 _ _ rfl) rfl) q776) q777
   have q781 := Oom.fuse_left _ _ _ _ _ _ q723 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q782 := Oom.fuse_left _ _ _ _ _ _ q781 q530 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q783 := Oom.fuse_cancel _ _ _ _ _ _ q782 q516 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q784 := Oom.fuse_both _ _ _ _ _ _ q783 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q785 := Oom.fuse_left _ _ _ _ _ _ q728 q96 (Int.negSucc 9) (Int.negSucc 9) rfl
   have q786 := Oom.fuse_left _ _ _ _ _ _ q785 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q787 := Oom.fuse_cancel _ _ _ _ _ _ q786 q530 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q788 := Oom.fuse_both _ _ _ _ _ _ q787 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q789 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.H_eq c))
   have q790 := Oom.fuse_right _ _ _ _ _ _ q7 q96 (Int.ofNat 10) (Int.negSucc 9) rfl
   have q791 := Oom.fuse_left _ _ _ _ _ _ q790 q547 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q792 := Oom.fuse_cancel _ _ _ _ _ _ q791 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q793 := Oom.fuse_both _ _ _ _ _ _ q792 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q794 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dH :))
   have q795 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
   have q796 := Oom.fuse_cancel _ _ _ _ _ _ q20 q96 (Int.negSucc 9) (Int.ofNat 10) rfl
   have q797 := Oom.fuse_cancel _ _ _ _ _ _ q796 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q798 := Oom.fuse_both _ _ _ _ _ _ q797 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q799 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
   have q800 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (10 * c.dJ)) (Oom.dot (Int.ofNat 10) q96 Oom.dotZ))) q799
   have q801 := Oom.fuse_pos _ _ _ _ _ _ q798 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q800
   have q802 := Oom.fuse_left _ _ _ _ _ _ q790 (Oom.V (10 * c.dJ)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q803 := Oom.fuse_cancel _ _ _ _ _ _ q802 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q804 := Oom.fuse_both _ _ _ _ _ _ q803 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q805 := Oom.fuse_neg _ _ _ _ _ _ q804 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q801
   have q806 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V c.dH) (Oom.dot (Int.ofNat 1) (Oom.V (10 * c.dJ)) Oom.dotZ)))) _ q795 q805
   have q807 := Oom.fuse_cancel _ _ _ _ _ _ q796 (Oom.V c.dH) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q808 := Oom.fuse_both _ _ _ _ _ _ q807 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q809 := Oom.fuse_pos _ _ _ _ _ _ q808 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q806)
   have q810 := Oom.fuse_left _ _ _ _ _ _ q790 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q811 := Oom.fuse_cancel _ _ _ _ _ _ q810 q547 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q812 := Oom.fuse_both _ _ _ _ _ _ q811 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q813 := Oom.fuse_neg _ _ _ _ _ _ q812 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q809
   have q814 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q547 (Oom.dot (Int.ofNat 1) (Oom.V c.dH) Oom.dotZ)))) _ q794 q813
   have q815 := Oom.fuse_cancel _ _ _ _ _ _ q796 q547 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q816 := Oom.fuse_both _ _ _ _ _ _ q815 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q817 := Oom.fuse_pos _ _ _ _ _ _ q816 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q814)
   have q818 := Oom.fuse_neg _ _ _ _ _ _ q793 rfl rfl rfl false false q817
   have q819 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.H) (Oom.dot (Int.ofNat 1) q547 Oom.dotZ)))) _ q789 q818
   have q820 := Oom.fuse_cancel _ _ _ _ _ _ q796 (Oom.L c.H) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q821 := Oom.fuse_both _ _ _ _ _ _ q820 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q822 := Oom.fuse_pos _ _ _ _ _ _ q821 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q819)
   have q823 := Oom.fuse_pos _ _ _ _ _ _ q788 rfl rfl rfl true _ q822 (Oom.FM.Forward.toHolds _ _ q632)
   have q824 := Oom.fuse_neg _ _ _ _ _ _ q784 rfl rfl rfl false false q823
   have q825 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
   have q826 := Oom.fuse_both _ _ _ _ _ _ q825 q6 (Int.ofNat 20) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999979) rfl
   have q827 := Oom.fuse_cancel _ _ _ _ _ _ q826 q96 (Int.negSucc 9) (Int.ofNat 1) rfl
   have q828 := Oom.fuse_both _ _ _ _ _ _ q827 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q829 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980) (Int.ofNat 1)
   have q830 := Oom.fuse_right _ _ _ _ _ _ q829 q9 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999979999999999999999999) rfl
   have q831 := Oom.fuse_cancel _ _ _ _ _ _ q830 q6 (Int.negSucc 9999999999999999979) (Int.ofNat 1) rfl
   have q832 := Oom.fuse_both _ _ _ _ _ _ q831 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q833 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980000000000000000000) (Int.ofNat 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q834 := Oom.fuse_cancel _ _ _ _ _ _ q833 q9 (Int.negSucc 9999999999999999979999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q835 := @Eq.refl ℤ (Int.negSucc 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q836 := Oom.fuse_both _ _ _ _ _ _ q834 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q835
   have q837 := Oom.fuse_pos _ _ _ _ _ _ q836 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q337
   have q838 := Oom.fuse_pos _ _ _ _ _ _ q832 rfl rfl rfl true _ q837 q356
   have q839 := Oom.fuse_pos _ _ _ _ _ _ q828 rfl rfl rfl true _ q838 q410
   have q840 := Oom.fuse_cancel _ _ _ _ _ _ q723 q516 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q841 := Oom.fuse_both _ _ _ _ _ _ q840 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q842 := Oom.fuse_neg _ _ _ _ _ _ q841 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q839
   have q843 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q780 q824 q842)
   have q844 := Oom.fuse_cancel _ _ _ _ _ _ q729 q516 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q845 := Oom.fuse_both _ _ _ _ _ _ q844 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q846 := Oom.fuse_pos _ _ _ _ _ _ q845 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q843
   have q847 := Oom.fuse_left _ _ _ _ _ _ q723 q516 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q848 := Oom.fuse_cancel _ _ _ _ _ _ q847 q150 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q849 := Oom.fuse_both _ _ _ _ _ _ q848 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q850 := Oom.fuse_neg _ _ _ _ _ _ q849 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q846
   have q851 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q150 (Oom.dot (Int.ofNat 1) q516 Oom.dotZ)))) _ q775 q850
   have q852 := Oom.fuse_cancel _ _ _ _ _ _ q729 q150 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q853 := Oom.fuse_both _ _ _ _ _ _ q852 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q854 := Oom.fuse_pos _ _ _ _ _ _ q853 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q851)
   have q855 := Oom.fuse_left _ _ _ _ _ _ q723 q150 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q856 := Oom.fuse_cancel _ _ _ _ _ _ q855 q734 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q857 := Oom.fuse_both _ _ _ _ _ _ q856 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q858 := Oom.fuse_neg _ _ _ _ _ _ q857 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q854
   have q859 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q734 (Oom.dot (Int.ofNat 1) q150 Oom.dotZ)))) _ q774 q858
   have q860 := Oom.fuse_pos _ _ _ _ _ _ q748 rfl rfl rfl true _ q773 (Oom.FM.Forward.toHolds _ _ q859)
   have q861 := Oom.fuse_neg _ _ _ _ _ _ q744 rfl rfl rfl false false q860
   have q862 := Oom.fuse_left _ _ _ _ _ _ q20 q6 (Int.ofNat 20) (Int.ofNat 20) rfl
   have q863 := Oom.fuse_both _ _ _ _ _ _ q862 q96 (Int.negSucc 9) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000009) rfl
   have q864 := Oom.fuse_cancel _ _ _ _ _ _ q863 q93 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q865 := Oom.fuse_both _ _ _ _ _ _ q864 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q866 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000010) (Int.ofNat 1)
   have q867 := Oom.fuse_both _ _ _ _ _ _ q866 q6 (Int.ofNat 20) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000009999999999999999979) rfl
   have q868 := Oom.fuse_cancel _ _ _ _ _ _ q867 q96 (Int.negSucc 1000000000000000009) (Int.ofNat 1) rfl
   have q869 := Oom.fuse_both _ _ _ _ _ _ q868 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q870 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000009999999999999999980) (Int.ofNat 1)
   have q871 := Oom.fuse_right _ _ _ _ _ _ q870 q9 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000009999999999999999979999999999999999999) rfl
   have q872 := Oom.fuse_cancel _ _ _ _ _ _ q871 q6 (Int.negSucc 1000000000000000009999999999999999979) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q873 := Oom.fuse_both _ _ _ _ _ _ q872 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q874 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000009999999999999999980000000000000000000)
     (Int.ofNat 1000000000000000009999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q875 := Oom.fuse_cancel _ _ _ _ _ _ q874 q9 (Int.negSucc 1000000000000000009999999999999999979999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q876 := @Eq.refl ℤ (Int.negSucc 1000000000000000009999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q877 := Oom.fuse_both _ _ _ _ _ _ q875 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q876
   have q878 := Oom.fuse_pos _ _ _ _ _ _ q877 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q337
   have q879 := Oom.fuse_pos _ _ _ _ _ _ q873 rfl rfl rfl true _ q878 q356
   have q880 := Oom.fuse_pos _ _ _ _ _ _ q869 rfl rfl rfl true _ q879 q410
   have q881 := Oom.fuse_pos _ _ _ _ _ _ q865 rfl rfl rfl true _ q880 q425
   have q882 := Oom.fuse_cancel _ _ _ _ _ _ q724 q721 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q883 := Oom.fuse_both _ _ _ _ _ _ q882 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q884 := Oom.fuse_neg _ _ _ _ _ _ q883 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q881
   have q885 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q740 q861 q884)
   have q886 := Oom.fuse_pos _ _ _ _ _ _ q732 rfl rfl rfl true _ Oom.miss_zero q885
   have q887 := Oom.fuse_neg _ _ _ _ _ _ q727 rfl rfl rfl false false q886
   have q888 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q83 (Oom.dot (Int.ofNat 1) q721 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q720) q887
   have q889 := Oom.fuse_pos _ _ _ _ _ _ q102 rfl rfl rfl true _ q719 (Oom.FM.Forward.toHolds _ _ q888)
   have q890 := Oom.fuse_neg _ _ _ _ _ _ q92 rfl rfl rfl false false q889
   have q891 := Oom.FM.Forward.lift2 _ _ _ q88 q890 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q86 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q73 q70 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q499)
   have q892 := Oom.fuse_pos _ _ _ _ _ _ q81 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q891)
   have q893 := Oom.fuse_neg _ _ _ _ _ _ q76 rfl rfl rfl false false q892
   have q894 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q28 (Oom.dot (Int.ofNat 1) q70 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q14 _ (@Oom.eq_le q14 _ (@Nat.card_prod _ _))) q893
   have q895 := Oom.fuse_pos _ _ _ _ _ _ q44 rfl rfl rfl true _ q68 (Oom.FM.Forward.toHolds _ _ q894)
   have q896 := Oom.fuse_neg _ _ _ _ _ _ q37 rfl rfl rfl false false q895
   have q897 := Oom.fuse_left _ _ _ _ _ _ q38 q9 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q898 := Oom.fuse_left _ _ _ _ _ _ q897 q6 (Int.negSucc 9999) (Int.negSucc 9999) (@Eq.refl ℤ (Int.negSucc 9999))
   have q899 := Oom.fuse_right _ _ _ _ _ _ q898 q93 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
   have q900 := Oom.fuse_cancel _ _ _ _ _ _ q899 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q901 := Oom.fuse_both _ _ _ _ _ _ q900 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q902 := Oom.fuse_left _ _ _ _ _ _ q377 (Oom.V s.src.tBits) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q903 := Oom.fuse_left _ _ _ _ _ _ q902 q9 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q904 := Oom.fuse_left _ _ _ _ _ _ q903 q6 (Int.negSucc 9999) (Int.negSucc 9999) (@Eq.refl ℤ (Int.negSucc 9999))
   have q905 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999)
   have q906 := Oom.fuse_right _ _ _ _ _ _ q904 q96 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) q905
   have q907 := Oom.fuse_cancel _ _ _ _ _ _ q906 q93 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
   have q908 := Oom.fuse_both _ _ _ _ _ _ q907 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q909 := Oom.fuse_left _ _ _ _ _ _ q382 (Oom.V s.src.tBits) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q910 := Oom.fuse_left _ _ _ _ _ _ q909 q9 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q911 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999)
   have q912 := Oom.fuse_both _ _ _ _ _ _ q910 q6 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q911
   have q913 := Oom.fuse_cancel _ _ _ _ _ _ q912 q96 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q914 := Oom.fuse_both _ _ _ _ _ _ q913 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q915 := Oom.fuse_left _ _ _ _ _ _ q386 (Oom.V s.src.tBits) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q916 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995)
   have q917 := Oom.fuse_both _ _ _ _ _ _ q915 q9 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) q916
   have q918 := Oom.fuse_cancel _ _ _ _ _ _ q917 q6 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q919 := Oom.fuse_both _ _ _ _ _ _ q918 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q920 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
   have q921 := Oom.fuse_left _ _ _ _ _ _ q920 (Oom.V s.src.tBits) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q922 := Oom.fuse_cancel _ _ _ _ _ _ q921 q9 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q923 := Oom.fuse_both _ _ _ _ _ _ q922 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q490
   have q924 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q925 := Oom.fuse_cancel _ _ _ _ _ _ q924 (Oom.V s.src.tBits) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q926 := Oom.fuse_both _ _ _ _ _ _ q925 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.ofNat 0) (Int.negSucc 0) q490
   have q927 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor s.src.tBits)
   have q928 := Oom.fuse_pos _ _ _ _ _ _ q926 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q927
   have q929 := Oom.fuse_pos _ _ _ _ _ _ q923 rfl rfl rfl true _ q928 q337
   have q930 := Oom.fuse_pos _ _ _ _ _ _ q919 rfl rfl rfl true _ q929 q356
   have q931 := Oom.fuse_pos _ _ _ _ _ _ q914 rfl rfl rfl true _ q930 q410
   have q932 := Oom.fuse_pos _ _ _ _ _ _ q908 rfl rfl rfl true _ q931 q425
   have q933 := Oom.fuse_pos _ _ _ _ _ _ q901 rfl rfl rfl true _ q932 q440
   have q934 := Oom.fuse_cancel _ _ _ _ _ _ q13 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q935 := Oom.fuse_both _ _ _ _ _ _ q934 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q936 := Oom.fuse_neg _ _ _ _ _ _ q935 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q933
   have q937 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q33 q896 q936)
   have q938 := Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl true _ Oom.miss_zero q937
   have q939 := Oom.fuse_neg _ _ _ _ _ _ q19 rfl rfl rfl false false q938
   have q940 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V s.src.tBits) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q941 := Oom.fuse_cancel _ _ _ _ _ _ q940 q9 (Int.negSucc 3) (Int.ofNat 4) rfl
   have q942 := Oom.fuse_cancel _ _ _ _ _ _ q941 q6 (Int.ofNat 10000) (Int.negSucc 9999) (@Eq.refl ℤ (Int.ofNat 0))
   have q943 := Oom.fuse_cancel _ _ _ _ _ _ q942 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q944 := Oom.fuse_cancel _ _ _ _ _ _ q943 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q945 := Oom.fuse_both _ _ _ _ _ _ q944 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q947 := Oom.L q2
   have q950 := Oom.fuse_right _ _ _ _ _ _ q7 (Oom.V s.src.tBits) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q951 := Oom.fuse_right _ _ _ _ _ _ q950 q9 (Int.ofNat 4) (Int.negSucc 3) rfl
   have q952 := Oom.fuse_right _ _ _ _ _ _ q951 q6 (Int.negSucc 9999) (Int.ofNat 10000) (@Eq.refl ℤ (Int.ofNat 10000))
   have q953 := Oom.fuse_right _ _ _ _ _ _ q952 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q954 := Oom.fuse_left _ _ _ _ _ _ q953 q947 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q955 := Oom.fuse_cancel _ _ _ _ _ _ q954 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q956 := Oom.fuse_both _ _ _ _ _ _ q955 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q958 := Oom.L (q3 * c.P)
   let q959 := Oom.dot (Int.negSucc 0) q958 Oom.dotZ
   have q961 := fun (q957 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q947 q959))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ q2 (@Eq.refl ℕ (q3 * c.P))) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q958 q947 _ q959 rfl) q957)
   let q963 := Oom.dot (Int.negSucc 0) q47 Oom.dotZ
   have q967 := fun (q962 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q958 (Oom.dot (Int.negSucc 0) q151 q963)))) (q964 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q963)) (q965 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q151 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q958 _ _ _ (@Oom.Order.step _ _ q47 q151 _ q963 rfl) rfl) q962) q964 q965
   have q968 := Oom.fuse_left _ _ _ _ _ _ q952 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q969 := Oom.fuse_right _ _ _ _ _ _ q968 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q970 := Oom.fuse_left _ _ _ _ _ _ q969 q151 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q971 := Oom.fuse_cancel _ _ _ _ _ _ q970 q958 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q972 := Oom.fuse_both _ _ _ _ _ _ q971 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q973 := Oom.fuse_left _ _ _ _ _ _ q20 (Oom.V s.src.tBits) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q974 := Oom.fuse_cancel _ _ _ _ _ _ q973 q9 (Int.negSucc 3) (Int.ofNat 4) rfl
   have q975 := Oom.fuse_cancel _ _ _ _ _ _ q974 q6 (Int.ofNat 10000) (Int.negSucc 9999) rfl
   have q976 := Oom.fuse_left _ _ _ _ _ _ q975 q47 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q977 := Oom.fuse_cancel _ _ _ _ _ _ q976 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q978 := Oom.fuse_cancel _ _ _ _ _ _ q977 q151 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q979 := Oom.fuse_both _ _ _ _ _ _ q978 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q981 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Level.t_pow c s.src))
   have q983 := fun (q980 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q47 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ s.src.tBits)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ q981 (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ q47 _ _ rfl) q980)
   have q984 := Oom.fuse_left _ _ _ _ _ _ q950 (Oom.L (2 ^ s.src.tBits) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q985 := Oom.fuse_cancel _ _ _ _ _ _ q984 q47 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q986 := Oom.fuse_both _ _ _ _ _ _ q985 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q987 := Oom.fuse_cancel _ _ _ _ _ _ q940 (Oom.L (2 ^ s.src.tBits) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q988 := Oom.fuse_both _ _ _ _ _ _ q987 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q989 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ s.src.tBits :))
   have q990 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ s.src.tBits)) (Oom.dot (Int.negSucc 0) (Oom.V s.src.tBits) Oom.dotZ)) :) q989
   have q991 := Oom.fuse_pos _ _ _ _ _ _ q988 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q990
   have q992 := Oom.fuse_neg _ _ _ _ _ _ q986 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q991
   have q993 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q983 q992)
   have q994 := Oom.fuse_cancel _ _ _ _ _ _ q940 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q995 := Oom.fuse_both _ _ _ _ _ _ q994 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q996 := Oom.fuse_pos _ _ _ _ _ _ q995 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q993
   have q999 := fun (q997 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q151 q172))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@Scale.P_eq c))) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q168 q151 _ q172 rfl) q997)
   have q1000 := Oom.fuse_right _ _ _ _ _ _ q7 q9 (Int.ofNat 4) (Int.negSucc 3) rfl
   have q1001 := Oom.fuse_right _ _ _ _ _ _ q1000 q6 (Int.negSucc 9999) (Int.ofNat 10000) rfl
   have q1002 := Oom.fuse_right _ _ _ _ _ _ q1001 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1003 := Oom.fuse_left _ _ _ _ _ _ q1002 q168 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1004 := Oom.fuse_cancel _ _ _ _ _ _ q1003 q151 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1005 := Oom.fuse_both _ _ _ _ _ _ q1004 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1006 := Oom.fuse_cancel _ _ _ _ _ _ q20 q9 (Int.negSucc 3) (Int.ofNat 4) rfl
   have q1007 := Oom.fuse_cancel _ _ _ _ _ _ q1006 q6 (Int.ofNat 10000) (Int.negSucc 9999) rfl
   have q1008 := Oom.fuse_cancel _ _ _ _ _ _ q1007 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1009 := Oom.fuse_cancel _ _ _ _ _ _ q1008 q168 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1010 := Oom.fuse_both _ _ _ _ _ _ q1009 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q1013 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q169 Oom.dotZ)
   have q1014 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q535)
   have q1015 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q533)
   have q1017 := fun (q1011 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q168 (Oom.dot (Int.ofNat 1) q169 q191)))) (q1012 : Oom.Miss false q1013) => Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul
     (Binary.pow c.h q533) q1014) (Binary.pow 4 q1015) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q168 _ _ _ (@Oom.Order.step _ _ q170 q169 _ q191 rfl) rfl) q1011) q1012
   have q1018 := Oom.fuse_left _ _ _ _ _ _ q1002 q170 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1019 := Oom.fuse_left _ _ _ _ _ _ q1018 q169 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1020 := Oom.fuse_cancel _ _ _ _ _ _ q1019 q168 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1021 := Oom.fuse_both _ _ _ _ _ _ q1020 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1022 := Oom.fuse_left _ _ _ _ _ _ q1006 q6 (Int.ofNat 10000) (Int.ofNat 10000) rfl
   have q1023 := Oom.fuse_left _ _ _ _ _ _ q1022 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1024 := Oom.fuse_left _ _ _ _ _ _ q1023 q170 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1025 := Oom.fuse_cancel _ _ _ _ _ _ q1024 q169 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1026 := Oom.fuse_both _ _ _ _ _ _ q1025 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1027 := Oom.fuse_cancel _ _ _ _ _ _ q20 q6 (Int.ofNat 10000) (Int.negSucc 9999) rfl
   have q1028 := Oom.fuse_cancel _ _ _ _ _ _ q1027 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1029 := Oom.fuse_cancel _ _ _ _ _ _ q1028 q170 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1030 := Oom.fuse_both _ _ _ _ _ _ q1029 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q1032 := Oom.dot (Int.negSucc 0) (Oom.L q167) Oom.dotZ
   have q1036 := fun (q1031 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q170 (Oom.dot (Int.negSucc 0) q189 q1032)))) (q1033 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1032)) (q1034 : Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q189 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q170 _ _ _ (@Oom.Order.step _ _ _ q189 _ q1032 rfl) rfl) q1031) q1033 q1034
   have q1037 := Oom.fuse_right _ _ _ _ _ _ q7 q6 (Int.negSucc 9999) (Int.ofNat 10000) rfl
   have q1038 := Oom.fuse_right _ _ _ _ _ _ q1037 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1039 := Oom.fuse_left _ _ _ _ _ _ q1038 (Oom.L q167) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1040 := Oom.fuse_left _ _ _ _ _ _ q1039 q189 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1041 := Oom.fuse_cancel _ _ _ _ _ _ q1040 q170 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1042 := Oom.fuse_both _ _ _ _ _ _ q1041 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1043 := Oom.fuse_left _ _ _ _ _ _ q1027 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1044 := Oom.fuse_left _ _ _ _ _ _ q1043 (Oom.L q167) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1045 := Oom.fuse_cancel _ _ _ _ _ _ q1044 q189 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1046 := Oom.fuse_both _ _ _ _ _ _ q1045 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1047 := Oom.fuse_cancel _ _ _ _ _ _ q20 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1048 := Oom.fuse_cancel _ _ _ _ _ _ q1047 (Oom.L q167) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1049 := Oom.fuse_both _ _ _ _ _ _ q1048 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1050 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q167) (Oom.dot (Int.negSucc 0) q12 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q167))
   have q1051 := Oom.fuse_pos _ _ _ _ _ _ q1049 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1050
   have q1054 := fun (q1052 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q189 q361))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.h_eq c))) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q216 q189 _ q361 rfl) q1052)
   have q1055 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
   have q1056 := Oom.fuse_right _ _ _ _ _ _ q212 q6 (Int.negSucc 9999) (Int.ofNat 1) rfl
   have q1057 := Oom.fuse_left _ _ _ _ _ _ q1056 q214 (Int.negSucc 9999) (Int.negSucc 0) rfl
   have q1058 := Oom.fuse_cancel _ _ _ _ _ _ q1057 q216 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1059 := Oom.fuse_both _ _ _ _ _ _ q1058 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1060 := Oom.fuse_neg _ _ _ _ _ _ q1059 rfl rfl rfl false false q630
   have q1061 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q216 (Oom.dot (Int.negSucc 9999) q214 Oom.dotZ)))) _ q1055 q1060
   have q1062 := Oom.fuse_cancel _ _ _ _ _ _ q1027 q216 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1063 := Oom.fuse_both _ _ _ _ _ _ q1062 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1064 := Oom.fuse_pos _ _ _ _ _ _ q1063 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1061)
   have q1065 := Oom.fuse_left _ _ _ _ _ _ q1037 q216 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1066 := Oom.fuse_cancel _ _ _ _ _ _ q1065 q189 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1067 := Oom.fuse_both _ _ _ _ _ _ q1066 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1068 := Oom.fuse_neg _ _ _ _ _ _ q1067 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1064
   have q1069 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1054 q1068)
   have q1070 := Oom.fuse_pos _ _ _ _ _ _ q1046 rfl rfl rfl true _ q1051 q1069
   have q1071 := Oom.fuse_neg _ _ _ _ _ _ q1042 rfl rfl rfl false false q1070
   have q1072 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q1073 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
   have q1074 := Oom.fuse_right _ _ _ _ _ _ q1072 q9 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q1073
   have q1075 := Oom.fuse_cancel _ _ _ _ _ _ q1074 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1076 := Oom.fuse_both _ _ _ _ _ _ q1075 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1077 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q1078 := Oom.fuse_cancel _ _ _ _ _ _ q1077 q9 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1079 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q1080 := Oom.fuse_both _ _ _ _ _ _ q1078 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q1079
   have q1081 := Oom.fuse_pos _ _ _ _ _ _ q1080 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q337
   have q1082 := Oom.fuse_pos _ _ _ _ _ _ q1076 rfl rfl rfl false _ q1081 q356
   have q1083 := Oom.fuse_right _ _ _ _ _ _ q382 q6 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
   have q1084 := Oom.fuse_cancel _ _ _ _ _ _ q1083 q96 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1085 := Oom.fuse_both _ _ _ _ _ _ q1084 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1086 := Oom.fuse_pos _ _ _ _ _ _ q1085 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1082 q410
   have q1087 := Oom.fuse_right _ _ _ _ _ _ q377 q96 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
   have q1088 := Oom.fuse_cancel _ _ _ _ _ _ q1087 q93 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
   have q1089 := Oom.fuse_both _ _ _ _ _ _ q1088 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1090 := Oom.fuse_pos _ _ _ _ _ _ q1089 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1086 q425
   have q1091 := Oom.fuse_right _ _ _ _ _ _ q20 q93 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
   have q1092 := Oom.fuse_cancel _ _ _ _ _ _ q1091 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1093 := Oom.fuse_both _ _ _ _ _ _ q1092 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1094 := Oom.fuse_pos _ _ _ _ _ _ q1093 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1090 q440
   have q1095 := Oom.fuse_right _ _ _ _ _ _ q20 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1096 := Oom.fuse_cancel _ _ _ _ _ _ q1095 (Oom.L q167) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1097 := Oom.fuse_both _ _ _ _ _ _ q1096 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1098 := Oom.fuse_pos _ _ _ _ _ _ q1097 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1094 q1050
   let q1099 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q170 (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.negSucc 9999) q6 Oom.dotZ)))
   have q1100 := Oom.FM.Forward.constImp (Oom.Miss false q1099) _ q1098
   have q1101 := Oom.fuse_right _ _ _ _ _ _ q20 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
   have q1102 := Oom.fuse_cancel _ _ _ _ _ _ q1101 q189 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1103 := Oom.fuse_both _ _ _ _ _ _ q1102 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1104 := Oom.fuse_pos _ _ _ _ _ _ q341 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q337
   have q1105 := Oom.fuse_pos _ _ _ _ _ _ q239 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1104 q356
   have q1106 := Oom.fuse_pos _ _ _ _ _ _ q1103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1105 q1069
   have q1107 := Oom.FM.Forward.constImp (Oom.Miss false q1099) _ q1106
   have q1108 := Oom.FM.Forward.lift3 _ _ _ _ q1036 q1071 q1100 q1107
   have q1109 := Oom.fuse_pos _ _ _ _ _ _ q1030 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1108)
   have q1110 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
   have q1111 := Oom.fuse_right _ _ _ _ _ _ q448 q9 (Int.ofNat 4) (Int.negSucc 0) rfl
   have q1112 := Oom.fuse_left _ _ _ _ _ _ q1111 (Oom.L c.s) (Int.ofNat 4) (Int.ofNat 1) rfl
   have q1113 := Oom.fuse_cancel _ _ _ _ _ _ q1112 q169 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1114 := Oom.fuse_both _ _ _ _ _ _ q1113 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1115 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
   have q1116 := Oom.fuse_right _ _ _ _ _ _ q7 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1117 := Oom.fuse_left _ _ _ _ _ _ q1116 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1118 := Oom.fuse_cancel _ _ _ _ _ _ q1117 (Oom.L c.s) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1119 := Oom.fuse_both _ _ _ _ _ _ q1118 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1120 := Oom.fuse_cancel _ _ _ _ _ _ q20 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1121 := Oom.fuse_cancel _ _ _ _ _ _ q1120 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1122 := Oom.fuse_both _ _ _ _ _ _ q1121 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1123 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
   have q1124 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) (Oom.dot (Int.ofNat 1) q9 Oom.dotZ)) :) q1123
   have q1125 := Oom.fuse_pos _ _ _ _ _ _ q1122 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1124
   have q1126 := Oom.fuse_neg _ _ _ _ _ _ q1119 rfl rfl rfl false false q1125
   have q1127 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.s) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) Oom.dotZ))) :) _ q1115 q1126
   have q1128 := Oom.fuse_cancel _ _ _ _ _ _ q1120 (Oom.L c.s) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1129 := Oom.fuse_both _ _ _ _ _ _ q1128 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1130 := Oom.fuse_pos _ _ _ _ _ _ q1129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1127)
   have q1131 := Oom.fuse_neg _ _ _ _ _ _ q1114 rfl rfl rfl false false q1130
   have q1132 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q1133 := Oom.fuse_cancel _ _ _ _ _ _ q1132 q9 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1134 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q1135 := Oom.fuse_both _ _ _ _ _ _ q1133 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q1134
   have q1136 := Oom.fuse_pos _ _ _ _ _ _ q1135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q337
   have q1137 := Oom.fuse_cancel _ _ _ _ _ _ q1000 q169 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1138 := Oom.fuse_both _ _ _ _ _ _ q1137 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1139 := Oom.fuse_neg _ _ _ _ _ _ q1138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1136
   have q1140 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q169 (Oom.dot (Int.ofNat 4) (Oom.L c.s) Oom.dotZ)))) (Oom.Miss false q1013) _ q1110 q1131 q1139
   have q1141 := Oom.fuse_pos _ _ _ _ _ _ q1026 rfl rfl rfl true _ q1109 (Oom.FM.Forward.toHolds _ _ q1140)
   have q1142 := Oom.fuse_neg _ _ _ _ _ _ q1021 rfl rfl rfl false false q1141
   have q1143 := Oom.fuse_right _ _ _ _ _ _ q20 q9 (Int.negSucc 3) (Int.negSucc 3) rfl
   have q1144 := Oom.fuse_cancel _ _ _ _ _ _ q1143 q169 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1145 := Oom.fuse_both _ _ _ _ _ _ q1144 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1146 := Oom.fuse_pos _ _ _ _ _ _ q1135 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q337
   have q1147 := Oom.fuse_pos _ _ _ _ _ _ q1145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1146 (Oom.FM.Forward.toHolds _ _ q472)
   let q1148 := Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.negSucc 9999) q6 (Oom.dot (Int.ofNat 4) q9 Oom.dotZ))
   have q1149 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q168 q1148))) _ q1147
   have q1150 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1017 q1142 q1149)
   have q1151 := Oom.fuse_pos _ _ _ _ _ _ q1010 rfl rfl rfl true _ Oom.miss_zero q1150
   have q1152 := Oom.fuse_neg _ _ _ _ _ _ q1005 rfl rfl rfl false false q1151
   have q1153 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q999 q1152)
   have q1154 := Oom.fuse_pos _ _ _ _ _ _ q979 rfl rfl rfl true _ q996 q1153
   have q1155 := Oom.fuse_neg _ _ _ _ _ _ q972 rfl rfl rfl false false q1154
   have q1156 := Oom.fuse_right _ _ _ _ _ _ q20 (Oom.V s.src.tBits) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1157 := Oom.fuse_cancel _ _ _ _ _ _ q1156 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1158 := Oom.fuse_both _ _ _ _ _ _ q1157 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1159 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1160 := Oom.fuse_pos _ _ _ _ _ _ q1159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q927
   have q1161 := Oom.fuse_pos _ _ _ _ _ _ q1158 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1160 q993
   let q1162 := Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.negSucc 9999) q6 (Oom.dot (Int.ofNat 4) q9 (Oom.dot (Int.negSucc 0) (Oom.V s.src.tBits) Oom.dotZ)))
   let q1163 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q958 q1162)
   have q1164 := Oom.FM.Forward.constImp (Oom.Miss false q1163) _ q1161
   have q1165 := Oom.fuse_right _ _ _ _ _ _ q20 q9 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q1166 := Oom.fuse_right _ _ _ _ _ _ q1165 q6 (Int.negSucc 9999) (Int.negSucc 9999) rfl
   have q1167 := Oom.fuse_right _ _ _ _ _ _ q1166 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1168 := Oom.fuse_cancel _ _ _ _ _ _ q1167 q151 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1169 := Oom.fuse_both _ _ _ _ _ _ q1168 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1170 := Oom.fuse_pos _ _ _ _ _ _ q491 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q337
   have q1171 := Oom.fuse_pos _ _ _ _ _ _ q495 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1170 q356
   have q1172 := Oom.fuse_pos _ _ _ _ _ _ q487 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1171 q410
   have q1173 := Oom.fuse_pos _ _ _ _ _ _ q483 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1172 q425
   have q1174 := Oom.fuse_pos _ _ _ _ _ _ q478 rfl rfl rfl false _ q1173 q440
   have q1175 := Oom.fuse_pos _ _ _ _ _ _ q1169 rfl rfl rfl false _ q1174 q1153
   have q1176 := Oom.FM.Forward.constImp (Oom.Miss false q1163) _ q1175
   have q1177 := Oom.FM.Forward.lift3 _ _ _ _ q967 q1155 q1164 q1176
   have q1178 := Oom.fuse_cancel _ _ _ _ _ _ q943 q958 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1179 := Oom.fuse_both _ _ _ _ _ _ q1178 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1180 := Oom.fuse_pos _ _ _ _ _ _ q1179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1177)
   have q1181 := Oom.fuse_left _ _ _ _ _ _ q953 q958 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1182 := Oom.fuse_cancel _ _ _ _ _ _ q1181 q947 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1183 := Oom.fuse_both _ _ _ _ _ _ q1182 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1184 := Oom.fuse_neg _ _ _ _ _ _ q1183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1180
   have q1185 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q961 q1184)
   have q1186 := Oom.fuse_cancel _ _ _ _ _ _ q943 q947 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1187 := Oom.fuse_both _ _ _ _ _ _ q1186 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1188 := Oom.fuse_pos _ _ _ _ _ _ q1187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1185
   have q1189 := Oom.fuse_neg _ _ _ _ _ _ q956 rfl rfl rfl true true q1188
   have q1193 := fun (q1 : Nat.lt q2 q5) => have q949 := (fun (q946 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 0) q947 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q947 q17 _ _ rfl) q946) :); have q1190 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q949 q1189) :);
     have q1191 := (Oom.fuse_pos _ _ _ _ _ _ q945 rfl rfl rfl false _ Oom.miss_zero q1190 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q17 (Oom.dot (Int.ofNat 1) q15 Oom.dotZ)))) _
                                                                                                 (@Oom.Laws.L_leRow q5 _ (@Oom.eq_le q5 _ (@Nat.card_prod _ _))) q939 q1191 :)
   have q1195 := Oom.Laws.L_leRow _ _ (Oom.eq_le q2 _ (@Eq.refl ℕ (q3 * c.P)))
   have q1198 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q3 * c.P))
   have q1200 := fun (q1196 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q958 (Oom.dot (Int.ofNat 1) q151 (Oom.dot (Int.ofNat 1) q47 Oom.dotZ))))) (q1197 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU q959)) => And.left q1198 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q958 _ _ _ (@Oom.Order.step _ _ q47 q151 _ _ rfl) rfl) q1196) q1197
   have q1201 := Oom.fuse_left _ _ _ _ _ _ q11 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1202 := Oom.fuse_right _ _ _ _ _ _ q1201 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1203 := Oom.fuse_left _ _ _ _ _ _ q1202 q151 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1204 := Oom.fuse_cancel _ _ _ _ _ _ q1203 q958 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1205 := Oom.fuse_both _ _ _ _ _ _ q1204 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1206 := Oom.fuse_left _ _ _ _ _ _ q40 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1207 := Oom.fuse_cancel _ _ _ _ _ _ q1206 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1208 := Oom.fuse_cancel _ _ _ _ _ _ q1207 q151 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1209 := Oom.fuse_both _ _ _ _ _ _ q1208 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1210 := Oom.fuse_pos _ _ _ _ _ _ q1209 rfl rfl rfl true _ q60 (Oom.FM.Forward.toHolds _ _ q511)
   have q1211 := Oom.fuse_neg _ _ _ _ _ _ q1205 rfl rfl rfl false false q1210
   have q1212 := Oom.FM.Forward.lift2 _ _ _ q1200 q1211 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q959 _ q1162 (@Oom.fuse_cancel _ _ _ _ _ q1162 q13 q958 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q933)
   have q1213 := Oom.fuse_cancel _ _ _ _ _ _ q24 q958 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1214 := Oom.fuse_both _ _ _ _ _ _ q1213 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1215 := Oom.fuse_pos _ _ _ _ _ _ q1214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1212)
   have q1216 := Oom.fuse_left _ _ _ _ _ _ q13 q958 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1217 := Oom.fuse_cancel _ _ _ _ _ _ q1216 q947 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1218 := Oom.fuse_both _ _ _ _ _ _ q1217 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1219 := Oom.fuse_neg _ _ _ _ _ _ q1218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1215
   have q1225 := fun (q1223 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 q31))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ q5 (@Oom.eq_bwd _ q5 (@Nat.card_prod _ _))) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q15 q17 _ q31 rfl) q1223)
   let q1227 := Oom.dot (Int.negSucc 0) q29 Oom.dotZ
   have q1231 := fun (q1226 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q15 (Oom.dot (Int.negSucc 0) q28 q1227)))) (q1228 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1227)) (q1229 : Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q28 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q15 _ _ _ (@Oom.Order.step _ _ q29 q28 _ q1227 rfl) rfl) q1226) q1228 q1229
   have q1232 := Oom.fuse_left _ _ _ _ _ _ q953 q29 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1233 := Oom.fuse_left _ _ _ _ _ _ q1232 q28 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1234 := Oom.fuse_cancel _ _ _ _ _ _ q1233 q15 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1235 := Oom.fuse_both _ _ _ _ _ _ q1234 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1236 := Oom.fuse_cancel _ _ _ _ _ _ q975 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1237 := Oom.fuse_left _ _ _ _ _ _ q1236 q29 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1238 := Oom.fuse_cancel _ _ _ _ _ _ q1237 q28 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1239 := Oom.fuse_both _ _ _ _ _ _ q1238 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1242 := fun (q1240 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q29 q963))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Nat.card_fin q3))) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q47 q29 _ q963 rfl) q1240)
   have q1243 := Oom.fuse_left _ _ _ _ _ _ q950 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1244 := Oom.fuse_cancel _ _ _ _ _ _ q1243 q29 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1245 := Oom.fuse_both _ _ _ _ _ _ q1244 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1246 := Oom.fuse_neg _ _ _ _ _ _ q1245 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q996
   have q1247 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1242 q1246)
   have q1248 := Oom.fuse_cancel _ _ _ _ _ _ q940 q29 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1249 := Oom.fuse_both _ _ _ _ _ _ q1248 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1250 := Oom.fuse_pos _ _ _ _ _ _ q1249 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1247
   have q1253 := fun (q1251 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q28 q86))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ q14 (@Oom.eq_bwd _ q14 (@Nat.card_prod _ _))) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q70 q28 _ q86 rfl) q1251)
   let q1255 := Oom.dot (Int.negSucc 0) q84 Oom.dotZ
   have q1259 := fun (q1254 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q70 (Oom.dot (Int.negSucc 0) q83 q1255)))) (q1256 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1255)) (q1257 : Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q83 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q70 _ _ _ (@Oom.Order.step _ _ q84 q83 _ q1255 rfl) rfl) q1254) q1256 q1257
   have q1260 := Oom.fuse_left _ _ _ _ _ _ q1002 q84 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1261 := Oom.fuse_left _ _ _ _ _ _ q1260 q83 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1262 := Oom.fuse_cancel _ _ _ _ _ _ q1261 q70 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1263 := Oom.fuse_both _ _ _ _ _ _ q1262 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1264 := Oom.fuse_left _ _ _ _ _ _ q20 q9 (Int.negSucc 3) (Int.negSucc 3) rfl
   have q1265 := Oom.fuse_both _ _ _ _ _ _ q1264 q6 (Int.ofNat 10000) (Int.ofNat 20) (Int.ofNat 10020) rfl
   have q1266 := Oom.fuse_right _ _ _ _ _ _ q1265 q96 (Int.negSucc 9) (Int.negSucc 9) rfl
   have q1267 := Oom.fuse_right _ _ _ _ _ _ q1266 q93 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1268 := Oom.fuse_left _ _ _ _ _ _ q1267 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1269 := Oom.fuse_left _ _ _ _ _ _ q1268 q84 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1270 := Oom.fuse_cancel _ _ _ _ _ _ q1269 q83 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1271 := Oom.fuse_both _ _ _ _ _ _ q1270 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1272 := Oom.fuse_cancel _ _ _ _ _ _ q1006 q6 (Int.ofNat 10020) (Int.negSucc 10019) rfl
   have q1273 := Oom.fuse_cancel _ _ _ _ _ _ q1272 q96 (Int.negSucc 9) (Int.ofNat 10) rfl
   have q1274 := Oom.fuse_cancel _ _ _ _ _ _ q1273 q93 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1275 := Oom.fuse_cancel _ _ _ _ _ _ q1274 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1276 := Oom.fuse_cancel _ _ _ _ _ _ q1275 q84 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1277 := Oom.fuse_both _ _ _ _ _ _ q1276 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1280 := fun (q1278 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q84 q712))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Nat.card_fin q4))) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q114 q84 _ q712 rfl) q1278)
   have q1281 := Oom.fuse_right _ _ _ _ _ _ q1000 q6 (Int.negSucc 10019) (Int.ofNat 10020) rfl
   have q1282 := Oom.fuse_right _ _ _ _ _ _ q1281 q96 (Int.ofNat 10) (Int.negSucc 9) rfl
   have q1283 := Oom.fuse_right _ _ _ _ _ _ q1282 q93 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1284 := Oom.fuse_right _ _ _ _ _ _ q1283 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1285 := Oom.fuse_left _ _ _ _ _ _ q1284 q114 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1286 := Oom.fuse_cancel _ _ _ _ _ _ q1285 q84 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1287 := Oom.fuse_both _ _ _ _ _ _ q1286 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1288 := Oom.binary_eq _ _ (Scale.q_eq c) (Binary.div q534 (Binary.pow 20 q535))
   have q1289 := Binary.div (@Oom.binary_eq _ _ (@Scale.P_eq c) (@Binary.div _ _ (Binary.mul (Binary.pow c.h q533) q1014) (Binary.pow 4 q1015))) q1288
   have q1290 := Oom.binary_eq _ _ (Scale.T_eq c) (Binary.pow c.dT q533)
   have q1291 := Oom.fuse_left _ _ _ _ _ _ q1283 q120 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1292 := Oom.fuse_right _ _ _ _ _ _ q1291 q12 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1293 := Oom.fuse_left _ _ _ _ _ _ q1292 q119 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1294 := Oom.fuse_cancel _ _ _ _ _ _ q1293 q114 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1295 := Oom.fuse_both _ _ _ _ _ _ q1294 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1296 := Oom.fuse_left _ _ _ _ _ _ q1273 q93 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1297 := Oom.fuse_left _ _ _ _ _ _ q1296 q120 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1298 := Oom.fuse_cancel _ _ _ _ _ _ q1297 q12 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1299 := Oom.fuse_cancel _ _ _ _ _ _ q1298 q119 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1300 := Oom.fuse_both _ _ _ _ _ _ q1299 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1304 := fun (q1301 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q119 (Oom.dot (Int.ofNat 1) q150 (Oom.dot (Int.negSucc 0) q151 Oom.dotZ))))) (q1302 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q150 Oom.dotZ))) => Oom.Laws.L_div_exact _ _ _ rfl (@Oom.binary_eq _ _ (@Scale.P_eq c) (@Binary.div _ _ (Binary.mul (Binary.pow c.h q533) q1014) (Binary.pow 4 q1015))) q1288 (@Oom.Order.restore _ _ _ _
     (@Oom.Order.ins _ q119 _ _ _ (@Oom.Order.step _ _ q151 q150 _ _ rfl) rfl) q1301) q1302
   have q1305 := Oom.fuse_right _ _ _ _ _ _ q1282 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1306 := Oom.fuse_left _ _ _ _ _ _ q1305 q151 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1307 := Oom.fuse_left _ _ _ _ _ _ q1306 q150 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1308 := Oom.fuse_cancel _ _ _ _ _ _ q1307 q119 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1309 := Oom.fuse_both _ _ _ _ _ _ q1308 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1310 := Oom.fuse_both _ _ _ _ _ _ q1264 q6 (Int.ofNat 10020) (Int.negSucc 19) (Int.ofNat 10000) rfl
   have q1311 := Oom.fuse_cancel _ _ _ _ _ _ q1310 q96 (Int.negSucc 9) (Int.ofNat 10) rfl
   have q1312 := Oom.fuse_left _ _ _ _ _ _ q1311 q12 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1313 := Oom.fuse_left _ _ _ _ _ _ q1312 q151 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1314 := Oom.fuse_cancel _ _ _ _ _ _ q1313 q150 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1315 := Oom.fuse_both _ _ _ _ _ _ q1314 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1316 := Oom.fuse_pos _ _ _ _ _ _ q1315 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q1148 _ q1008 q151 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero q1153) (Oom.FM.Forward.toHolds _ _ q851)
   have q1317 := Oom.fuse_neg _ _ _ _ _ _ q1309 rfl rfl rfl false false q1316
   have q1318 := Oom.fuse_right _ _ _ _ _ _ q20 q6 (Int.ofNat 20) (Int.ofNat 20) rfl
   have q1319 := Oom.fuse_right _ _ _ _ _ _ q1318 q96 (Int.negSucc 9) (Int.negSucc 9) rfl
   have q1320 := Oom.fuse_cancel _ _ _ _ _ _ q1319 q150 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1321 := Oom.fuse_both _ _ _ _ _ _ q1320 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1322 := Oom.fuse_pos _ _ _ _ _ _ q836 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q337
   have q1323 := Oom.fuse_pos _ _ _ _ _ _ q832 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1322 q356
   have q1324 := Oom.fuse_pos _ _ _ _ _ _ q828 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1323 q410
   have q1325 := Oom.fuse_pos _ _ _ _ _ _ q1321 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1324 q643
   let q1326 := Oom.dot (Int.ofNat 10) q96 (Oom.dot (Int.negSucc 10019) q6 (Oom.dot (Int.ofNat 4) q9 Oom.dotZ))
   have q1327 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q119 (Oom.dot (Int.negSucc 0) q12 q1326)))) _ q1325
   have q1328 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1304 q1317 q1327)
   have q1329 := Oom.fuse_pos _ _ _ _ _ _ q1300 rfl rfl rfl true _ q768 q1328
   have q1330 := Oom.fuse_neg _ _ _ _ _ _ q1295 rfl rfl rfl false false q1329
   have q1331 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q1332 := Oom.fuse_cancel _ _ _ _ _ _ q1331 q9 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1333 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q1334 := Oom.fuse_both _ _ _ _ _ _ q1332 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q1333
   have q1335 := Oom.fuse_pos _ _ _ _ _ _ q1334 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q337
   have q1336 := Oom.fuse_right _ _ _ _ _ _ q382 q9 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
   have q1337 := Oom.fuse_cancel _ _ _ _ _ _ q1336 q6 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1338 := Oom.fuse_both _ _ _ _ _ _ q1337 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1339 := Oom.fuse_pos _ _ _ _ _ _ q1338 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1335 q356
   have q1340 := Oom.fuse_right _ _ _ _ _ _ q377 q6 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
   have q1341 := Oom.fuse_cancel _ _ _ _ _ _ q1340 q96 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
   have q1342 := Oom.fuse_both _ _ _ _ _ _ q1341 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1343 := Oom.fuse_pos _ _ _ _ _ _ q1342 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1339 q410
   have q1344 := Oom.fuse_right _ _ _ _ _ _ q20 q96 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
   have q1345 := Oom.fuse_cancel _ _ _ _ _ _ q1344 q93 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1346 := Oom.fuse_both _ _ _ _ _ _ q1345 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1347 := Oom.fuse_pos _ _ _ _ _ _ q1346 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1343 q425
   have q1348 := Oom.fuse_right _ _ _ _ _ _ q20 q93 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1349 := Oom.fuse_cancel _ _ _ _ _ _ q1348 q120 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1350 := Oom.fuse_both _ _ _ _ _ _ q1349 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1351 := Oom.fuse_pos _ _ _ _ _ _ q1350 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1347 q145
   have q1352 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q114 (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.ofNat 1) q93 q1326))))) _ q1351
   have q1353 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q114 (Oom.dot (Int.negSucc 0) q119 (Oom.dot (Int.ofNat 1) q120 Oom.dotZ))))) (Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU q711)) _ (Oom.Laws.L_div_exact _ _ _ rfl q1289 q1290) q1330 q1352
   have q1354 := Oom.fuse_cancel _ _ _ _ _ _ q1275 q114 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1355 := Oom.fuse_both _ _ _ _ _ _ q1354 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1356 := Oom.fuse_pos _ _ _ _ _ _ q1355 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1353)
   have q1357 := Oom.fuse_neg _ _ _ _ _ _ q1287 rfl rfl rfl false false q1356
   have q1358 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1280 q1357)
   have q1359 := Oom.fuse_pos _ _ _ _ _ _ q1277 rfl rfl rfl true _ Oom.miss_zero q1358
   have q1361 := Oom.eq_bwd _ _ (Nat.card_prod (Fin c.T) (Fin c.q))
   have q1363 := fun (q1360 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q83 q737))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1361) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q721 q83 _ q737 rfl) q1360)
   have q1364 := Oom.fuse_right _ _ _ _ _ _ q521 q93 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1365 := Oom.fuse_left _ _ _ _ _ _ q1364 q721 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1366 := Oom.fuse_cancel _ _ _ _ _ _ q1365 q83 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1367 := Oom.fuse_both _ _ _ _ _ _ q1366 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1372 := fun (q1368 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q721 (Oom.dot (Int.negSucc 0) q734 (Oom.dot (Int.negSucc 0) q735 Oom.dotZ))))) (q1369 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q735 Oom.dotZ))) (q1370 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q734 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q721 _ _ _
     (@Oom.Order.step _ _ q735 q734 _ _ rfl) rfl) q1368) q1369 q1370
   have q1373 := Oom.fuse_left _ _ _ _ _ _ q1364 q735 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1374 := Oom.fuse_left _ _ _ _ _ _ q1373 q734 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1375 := Oom.fuse_cancel _ _ _ _ _ _ q1374 q721 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1376 := Oom.fuse_both _ _ _ _ _ _ q1375 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1377 := Oom.fuse_left _ _ _ _ _ _ q526 q93 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1378 := Oom.fuse_left _ _ _ _ _ _ q1377 q735 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1379 := Oom.fuse_cancel _ _ _ _ _ _ q1378 q734 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1380 := Oom.fuse_both _ _ _ _ _ _ q1379 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1382 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (Nat.card_fin c.T))
   have q1384 := fun (q1381 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q735 q711))) => Oom.Laws.L_leRow _ _ q1382 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q120 q735 _ q711 rfl) q1381)
   have q1385 := Oom.fuse_left _ _ _ _ _ _ q134 q120 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1386 := Oom.fuse_cancel _ _ _ _ _ _ q1385 q735 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1387 := Oom.fuse_both _ _ _ _ _ _ q1386 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1388 := Oom.fuse_neg _ _ _ _ _ _ q1387 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q148
   have q1389 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1384 q1388)
   have q1390 := Oom.fuse_cancel _ _ _ _ _ _ q138 q735 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1391 := Oom.fuse_both _ _ _ _ _ _ q1390 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1392 := Oom.fuse_pos _ _ _ _ _ _ q1391 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1389
   have q1394 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (Nat.card_fin c.q))
   have q1396 := fun (q1393 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q734 (Oom.dot (Int.negSucc 0) q150 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q1394 (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q150 q734 _ _ rfl) q1393)
   have q1397 := Oom.fuse_left _ _ _ _ _ _ q521 q150 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1398 := Oom.fuse_cancel _ _ _ _ _ _ q1397 q734 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1399 := Oom.fuse_both _ _ _ _ _ _ q1398 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1400 := Oom.fuse_cancel _ _ _ _ _ _ q526 q150 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1401 := Oom.fuse_both _ _ _ _ _ _ q1400 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1402 := Oom.fuse_pos _ _ _ _ _ _ q1401 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q643
   have q1403 := Oom.fuse_neg _ _ _ _ _ _ q1399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1402
   have q1404 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1396 q1403)
   have q1405 := Oom.fuse_pos _ _ _ _ _ _ q1380 rfl rfl rfl true _ q1392 q1404
   have q1406 := Oom.fuse_neg _ _ _ _ _ _ q1376 rfl rfl rfl false false q1405
   let q1407 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q721 (Oom.dot (Int.negSucc 0) q93 q638))
   have q1408 := Oom.fuse_cancel _ _ _ _ _ _ q1348 q735 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1409 := Oom.fuse_both _ _ _ _ _ _ q1408 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1410 := Oom.fuse_pos _ _ _ _ _ _ q1409 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1347 q1389
   have q1411 := Oom.FM.Forward.constImp (Oom.Miss false q1407) _ q1410
   have q1412 := Oom.fuse_cancel _ _ _ _ _ _ q1319 q734 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1413 := Oom.fuse_both _ _ _ _ _ _ q1412 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1414 := Oom.fuse_pos _ _ _ _ _ _ q1413 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1324 q1404
   have q1415 := Oom.FM.Forward.constImp (Oom.Miss false q1407) _ q1414
   have q1416 := Oom.FM.Forward.lift3 _ _ _ _ q1372 q1406 q1411 q1415
   have q1417 := Oom.fuse_cancel _ _ _ _ _ _ q526 q93 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1418 := Oom.fuse_cancel _ _ _ _ _ _ q1417 q721 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1419 := Oom.fuse_both _ _ _ _ _ _ q1418 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1420 := Oom.fuse_pos _ _ _ _ _ _ q1419 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1416)
   have q1421 := Oom.fuse_neg _ _ _ _ _ _ q1367 rfl rfl rfl false false q1420
   have q1422 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1363 q1421)
   have q1423 := Oom.fuse_pos _ _ _ _ _ _ q1271 rfl rfl rfl true _ q1359 q1422
   have q1424 := Oom.fuse_neg _ _ _ _ _ _ q1263 rfl rfl rfl false false q1423
   have q1425 := Oom.fuse_right _ _ _ _ _ _ q1165 q6 (Int.negSucc 10019) (Int.negSucc 10019) rfl
   have q1426 := Oom.fuse_right _ _ _ _ _ _ q1425 q96 (Int.ofNat 10) (Int.ofNat 10) rfl
   have q1427 := Oom.fuse_right _ _ _ _ _ _ q1426 q93 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1428 := Oom.fuse_right _ _ _ _ _ _ q1427 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1429 := Oom.fuse_cancel _ _ _ _ _ _ q1428 q84 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1430 := Oom.fuse_both _ _ _ _ _ _ q1429 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1431 := Oom.fuse_pos _ _ _ _ _ _ q699 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q337
   have q1432 := Oom.fuse_pos _ _ _ _ _ _ q695 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1431 q356
   have q1433 := Oom.fuse_pos _ _ _ _ _ _ q690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1432 q410
   have q1434 := Oom.fuse_pos _ _ _ _ _ _ q685 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1433 q425
   have q1435 := Oom.fuse_pos _ _ _ _ _ _ q706 rfl rfl rfl false _ q1434 q440
   have q1436 := Oom.fuse_pos _ _ _ _ _ _ q1430 rfl rfl rfl false _ q1435 q1358
   let q1437 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q70 q1148)
   have q1438 := Oom.FM.Forward.constImp (Oom.Miss false q1437) _ q1436
   have q1439 := Oom.fuse_pos _ _ _ _ _ _ q877 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q337
   have q1440 := Oom.fuse_pos _ _ _ _ _ _ q873 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1439 q356
   have q1441 := Oom.fuse_pos _ _ _ _ _ _ q869 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1440 q410
   have q1442 := Oom.fuse_pos _ _ _ _ _ _ q865 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1441 q425
   have q1443 := Oom.fuse_right _ _ _ _ _ _ q1319 q93 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1444 := Oom.fuse_cancel _ _ _ _ _ _ q1443 q83 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1445 := Oom.fuse_both _ _ _ _ _ _ q1444 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1446 := Oom.fuse_pos _ _ _ _ _ _ q1445 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1442 q1422
   have q1447 := Oom.FM.Forward.constImp (Oom.Miss false q1437) _ q1446
   have q1448 := Oom.FM.Forward.lift3 _ _ _ _ q1259 q1424 q1438 q1447
   have q1449 := Oom.fuse_cancel _ _ _ _ _ _ q1008 q70 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1450 := Oom.fuse_both _ _ _ _ _ _ q1449 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1451 := Oom.fuse_pos _ _ _ _ _ _ q1450 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1448)
   have q1452 := Oom.fuse_left _ _ _ _ _ _ q1002 q70 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1453 := Oom.fuse_cancel _ _ _ _ _ _ q1452 q28 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1454 := Oom.fuse_both _ _ _ _ _ _ q1453 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1455 := Oom.fuse_neg _ _ _ _ _ _ q1454 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1451
   have q1456 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1253 q1455)
   have q1457 := Oom.fuse_pos _ _ _ _ _ _ q1239 rfl rfl rfl true _ q1250 q1456
   have q1458 := Oom.fuse_neg _ _ _ _ _ _ q1235 rfl rfl rfl false false q1457
   let q1459 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q15 q1162)
   have q1460 := Oom.fuse_cancel _ _ _ _ _ _ q1156 q29 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1461 := Oom.fuse_both _ _ _ _ _ _ q1460 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1462 := Oom.fuse_pos _ _ _ _ _ _ q1461 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1160 q1247
   have q1463 := Oom.FM.Forward.constImp (Oom.Miss false q1459) _ q1462
   have q1464 := Oom.fuse_cancel _ _ _ _ _ _ q1167 q28 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1465 := Oom.fuse_both _ _ _ _ _ _ q1464 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1466 := Oom.fuse_pos _ _ _ _ _ _ q1465 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1174 q1456
   have q1467 := Oom.FM.Forward.constImp (Oom.Miss false q1459) _ q1466
   have q1468 := Oom.FM.Forward.lift3 _ _ _ _ q1231 q1458 q1463 q1467
   have q1469 := Oom.fuse_cancel _ _ _ _ _ _ q943 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1470 := Oom.fuse_both _ _ _ _ _ _ q1469 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1471 := Oom.fuse_pos _ _ _ _ _ _ q1470 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1468)
   have q1472 := Oom.fuse_left _ _ _ _ _ _ q953 q15 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1473 := Oom.fuse_cancel _ _ _ _ _ _ q1472 q17 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1474 := Oom.fuse_both _ _ _ _ _ _ q1473 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1475 := Oom.fuse_neg _ _ _ _ _ _ q1474 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1471
   have q1476 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1225 q1475)
   have q1477 := Oom.fuse_pos _ _ _ _ _ _ q945 rfl rfl rfl true _ Oom.miss_zero q1476
   have q1478 := Oom.fuse_left _ _ _ _ _ _ q953 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1479 := Oom.fuse_cancel _ _ _ _ _ _ q1478 q947 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1480 := Oom.fuse_both _ _ _ _ _ _ q1479 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1481 := Oom.fuse_neg _ _ _ _ _ _ q1480 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q1477
   have q1485 := fun (q1194 : Nat.lt q5 q2) => have q1222 := (fun (q1220 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q947 (Oom.dot (Int.negSucc 0) q17 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1194)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q17 q947 _ _ rfl) q1220) :); have q1482 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1222 q1481) :);
     have q1483 := (Oom.fuse_pos _ _ _ _ _ _ q1187 rfl rfl rfl false _ Oom.miss_zero q1482 :);
     (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q947 (Oom.dot (Int.ofNat 1) q958 Oom.dotZ)))) _ q1195 q1219 q1483 :)
   exact Nat.le_antisymm (Nat.le_of_not_gt q1193) (Nat.le_of_not_gt q1485))

/-- Cost allowance for summing over segment variables. Only the innermost
variable on each line needs joint visibility at distinct points; for
segments incident with terminals we'll pay separately for equality checks. -/
lemma hide (s : Stage c) :
    Hide (hidden s) (∑ l : Line s, tailFee l) := by
  apply Hide.pi; intro l
  rw [← zero_add (tailFee l)]
  apply Hide.prod (Hide.atom _ _)
  refine (Hide.pi (fun _ => Hide.edge _ _ _)).mono ?_
  rw [Fintype.sum_eq_single 0]
  · rw [if_pos rfl, edge_center, bits, tailFee]
  · intro i ne
    rw [if_neg ne, dist_self, zero_mul]

lemma output_read (a : s.Pos) (t : Tip c.k) :
    (hidden s).Has (center a) (fun h => output h a t) := by
  intro h h' rel
  have r := rel (a, t.2)
  simp only [output]
  split
  · exact r.1 rfl
  · exact (r.2 0).2 (if_pos rfl).symm

lemma edge_read (l : Line s) (j : Fin (s.Q + 1)) :
    (hidden s).Has (edge l j) (fun h => (h l).2 j) := by
  intro h h' rel
  exact ((rel l).2 j).1 rfl

lemma port_read (a : s.Pos) (t : Tip c.k) :
    (hidden s).Has (s.layout.contact t + center a) (fun h => ports h a t) := by
  intro h h' rel
  funext q
  apply edge_read
  rw [edge_contact]
  exact rel

variable (π : c.Partition) {r : Rep s.src}
  (cmd : s.Pos → Command s.src r.key) (z : c.Tick → c.Setting)

def gather (x : c.Tick → c.Socket) : s.GridInput r :=
  fun a => (cmd a).frame (populate z x)

lemma input_read (a : s.Pos) (t : Tip c.k) :
    (s.farView π).Has (s.terminal t) (fun x => input π (gather cmd z x) a t) := by
  intro x x' rel
  funext m
  exact congrFun (rel (pole t) rfl ((cmd a).read m.1) (π.symm (t, m.2.1), m.2.2.1)
    (by simp [Scale.slotPole])) m.2.2.2

/-- The cell inputs are read when translated to the cell center. -/
lemma cell_read (a : s.Pos) :
    ((s.cellView r).map (fun y => y + center a)).comap
      (fun p : (c.Tick → c.Socket) × Hidden s => image π (gather cmd z p.1) p.2 a) ≤
      (s.farView π).prod (hidden s) := by
  intro _ p p' rel y e
  subst e
  constructor
  · rintro rfl
    simp only [zero_add] at rel
    refine Prod.ext rfl (funext fun u => Prod.ext rfl (funext fun i => funext fun j => ?_))
    exact congrFun (output_read a (π i.1).1 rel.2) _
  · rintro t rfl
    exact port_read a t rel.2

end Splice
end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
