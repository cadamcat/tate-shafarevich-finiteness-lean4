-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Bench

/-! One-lane sign evaluation and its adaptive time budget.

Given a panel, produce processor for the job: per lane read metadata to get gate and
offsets, read exterior letters and incident cable values, and return sign. Use `scan_sign`
to scan lanes and multiply, guaranteeing correctness when per-lane and total times fit (see
Evaluate.lean).
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

namespace Index.Panel

variable {c : Scale} {f : Format c}
variable (w : Panel f) (k : Index f) (i : f.X)

/-- Exterior bit for given line shift. -/
def airBit (j : f.J) (s : Stripe c) (y : Inbox c) (b : Block c) :=
  y (w.ports.number (line (i.1, j))) (Seed.grid c (s + i.2, b))

/-- Exterior letter: read block if present. -/
def letter (y : Inbox c) (j : f.J) :=
  (w.ext (i.1, j)).elim 0 fun s => (Seed.blockEquiv c (w.airBit i j s y)).val

/-- Letter bits charged when present. -/
def letterTime (j : f.J) := if (w.ext (i.1, j)).isSome then L c else 0

lemma letter_read (j : f.J) : Read (fun y => w.letter i y j) (fun _ => w.letterTime i j) := by
  unfold letter letterTime
  cases w.ext (i.1, j) with
  | none => exact Read.const _
  | some s =>
    have h : Read (w.airBit i j s) (fun _ => L c) :=
      ((Read.array (fun _ => Read.bit _ _))).le (fun _ => by (set_option backward.isDefEq.respectTransparency false in
                                                              let q2 := block c
                                                              let q3 := Nat.card (Vec q2) * 1
                                                              let q5 := Oom.L q3
                                                              let q6 := Oom.L (Nat.card (Vec q2))
                                                              have q9 := fun (q4 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 (Oom.dot (Int.ofNat 1) (Oom.L 1) (Oom.dot (Int.ofNat 1) q6 Oom.dotZ)))))
                                                                (q7 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q3))
                                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q5 _ _ _ (@Oom.Order.step _ _ q6 _ _ _ rfl) rfl) q4) q7
                                                              have q10 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                              let q11 := Oom.V c.dp
                                                              have q12 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.ofNat 2000) (Int.negSucc 1999) rfl
                                                              have q13 := Oom.fuse_left _ _ _ _ _ _ q12 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q14 := Oom.fuse_left _ _ _ _ _ _ q13 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q17 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                              have q18 := Oom.fuse_left _ _ _ _ _ _ q17 q11 (Int.negSucc 1999) (Int.negSucc 1999) rfl
                                                              have q19 := Oom.fuse_left _ _ _ _ _ _ q18 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q22 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector q2))
                                                              have q23 := Oom.Laws.V_le _ _ (Oom.eq_le q2 _ (@Eq.refl ℕ (shield 2000 * c.dp)))
                                                              have q24 := Oom.fuse_cancel _ _ _ _ _ _ q17 q11 (Int.negSucc 1999) (Int.ofNat 2000) rfl
                                                              let q25 := Oom.V (shield 2000 * c.dp)
                                                              have q26 := Oom.fuse_cancel _ _ _ _ _ _ q24 q25 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q28 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (shield 2000 * c.dp)) _ (shield_eq 2000)
                                                              have q29 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q25 (Oom.dot (Int.ofNat 2000) q11 Oom.dotZ))) q28
                                                              have q30 := Oom.fuse_pos _ _ _ _ _ _ q27 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q29
                                                              have q31 := Oom.fuse_left _ _ _ _ _ _ q12 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              let q32 := Oom.V q2
                                                              have q33 := Oom.fuse_cancel _ _ _ _ _ _ q31 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q35 := Oom.fuse_neg _ _ _ _ _ _ q34 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q30
                                                              have q36 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 (Oom.dot (Int.ofNat 1) q25 Oom.dotZ)))) _ q23 q35
                                                              have q37 := Oom.fuse_cancel _ _ _ _ _ _ q24 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q39 := Oom.fuse_pos _ _ _ _ _ _ q38 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q36)
                                                              have q40 := Oom.fuse_left _ _ _ _ _ _ q12 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              let q41 := Oom.L (2 ^ q2)
                                                              have q42 := Oom.fuse_cancel _ _ _ _ _ _ q40 q41 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q44 := Oom.fuse_neg _ _ _ _ _ _ q43 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q39
                                                              have q45 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q41 (Oom.dot (Int.ofNat 1) q32 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _
                                                                (@Eq.refl ℕ (2 ^ q2 :))) q44
                                                              have q46 := Oom.fuse_cancel _ _ _ _ _ _ q24 q41 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q48 := Oom.fuse_pos _ _ _ _ _ _ q47 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q45)
                                                              have q49 := Oom.fuse_left _ _ _ _ _ _ q12 q41 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q52 := Oom.fuse_neg _ _ _ _ _ _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q48
                                                              have q53 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 1) q41 Oom.dotZ)))) _ q22 q52
                                                              have q54 := Oom.fuse_cancel _ _ _ _ _ _ q24 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                              have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q56 := Oom.fuse_pos _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q53)
                                                              have q57 := Oom.fuse_pos _ _ _ _ _ _ q21 rfl rfl rfl true _ q56 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                                                              have q58 := Oom.fuse_neg _ _ _ _ _ _ q16 rfl rfl rfl false false q57
                                                              let q60 := Oom.V (shield 1000000000000000000 * c.S)
                                                              have q62 := fun (q59 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) q60 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q60 q11 _ _ rfl) q59)
                                                              have q63 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                              have q64 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                              have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 q60 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q66 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                              have q67 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0)
                                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q66
                                                              let q69 := Oom.V (shield 1000000000000000000 * c.dS)
                                                              have q71 := fun (q68 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q69 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q69 _ _ _ rfl) q68)
                                                              let q73 := Oom.V (shield 1000000000000000000 * c.R)
                                                              have q75 := fun (q72 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q73 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q73 _ _ _ rfl) q72)
                                                              let q77 := Oom.V (shield 1000000000000000000 * c.R0)
                                                              have q79 := fun (q76 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q77 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q77 _ _ _ rfl) q76)
                                                              have q80 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                              let q83 := Oom.V (shield 1000000000000000000 * c.M)
                                                              have q85 := fun (q82 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q83 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q83 _ _ _ rfl) q82)
                                                              have q86 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                              have q90 := fun (q88 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q88)
                                                              have q91 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                              have q92 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q91)
                                                              have q93 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                              have q95 := Oom.fuse_pos _ _ _ _ _ _ q94 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q92
                                                              have q96 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q97 := Oom.fuse_cancel _ _ _ _ _ _ q96 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                              have q99 := Oom.fuse_neg _ _ _ _ _ _ q98 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q95
                                                              have q100 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q90 q99)
                                                              have q101 := Oom.fuse_pos _ _ _ _ _ _ q87 rfl rfl rfl true _ Oom.miss_zero q100
                                                              have q102 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                              have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 q83 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q104 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                              have q105 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q104
                                                              have q106 := Oom.fuse_neg _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q101
                                                              have q107 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q83 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q106
                                                              have q108 := Oom.fuse_cancel _ _ _ _ _ _ q17 q83 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                              have q110 := Oom.fuse_pos _ _ _ _ _ _ q109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q107)
                                                              have q111 := Oom.fuse_left _ _ _ _ _ _ q10 q83 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q112 := Oom.fuse_cancel _ _ _ _ _ _ q111 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q113 := Oom.fuse_both _ _ _ _ _ _ q112 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q104
                                                              have q114 := Oom.fuse_neg _ _ _ _ _ _ q113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q110
                                                              have q115 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q85 q114)
                                                              have q116 := Oom.fuse_pos _ _ _ _ _ _ q81 rfl rfl rfl true _ Oom.miss_zero q115
                                                              have q117 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                              have q118 := Oom.fuse_cancel _ _ _ _ _ _ q117 q77 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q119 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                              have q120 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                (Int.ofNat 1000000000000000000000000000000000000) q119
                                                              have q121 := Oom.fuse_neg _ _ _ _ _ _ q120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q116
                                                              have q122 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q77 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q121
                                                              have q123 := Oom.fuse_cancel _ _ _ _ _ _ q17 q77 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                              have q125 := Oom.fuse_pos _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q122)
                                                              have q126 := Oom.fuse_left _ _ _ _ _ _ q10 q77 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q119
                                                              have q129 := Oom.fuse_neg _ _ _ _ _ _ q128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q125
                                                              have q130 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q79 q129)
                                                              have q131 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                              have q133 := Oom.fuse_pos _ _ _ _ _ _ q132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q130
                                                              have q134 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                              have q135 := Oom.fuse_cancel _ _ _ _ _ _ q134 q73 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q136 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                              have q137 := Oom.fuse_both _ _ _ _ _ _ q135 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q136
                                                              have q138 := Oom.fuse_neg _ _ _ _ _ _ q137 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q133
                                                              have q139 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q73 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q138
                                                              have q140 := Oom.fuse_cancel _ _ _ _ _ _ q17 q73 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                              have q142 := Oom.fuse_pos _ _ _ _ _ _ q141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q139)
                                                              have q143 := Oom.fuse_left _ _ _ _ _ _ q10 q73 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q136
                                                              have q146 := Oom.fuse_neg _ _ _ _ _ _ q145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q142
                                                              have q147 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q75 q146)
                                                              have q148 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q149 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                              have q150 := Oom.fuse_pos _ _ _ _ _ _ q149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q147
                                                              have q151 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                              have q152 := Oom.fuse_cancel _ _ _ _ _ _ q151 q69 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q153 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                              have q154 := Oom.fuse_both _ _ _ _ _ _ q152 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q153
                                                              have q155 := Oom.fuse_neg _ _ _ _ _ _ q154 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q150
                                                              have q156 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q69 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q155
                                                              have q157 := Oom.fuse_cancel _ _ _ _ _ _ q17 q69 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q158 := Oom.fuse_both _ _ _ _ _ _ q157 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                              have q159 := Oom.fuse_pos _ _ _ _ _ _ q158 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q156)
                                                              have q160 := Oom.fuse_left _ _ _ _ _ _ q10 q69 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q161 := Oom.fuse_cancel _ _ _ _ _ _ q160 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q162 := Oom.fuse_both _ _ _ _ _ _ q161 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q153
                                                              have q163 := Oom.fuse_neg _ _ _ _ _ _ q162 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q159
                                                              have q164 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q71 q163)
                                                              have q165 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q166 := Oom.fuse_both _ _ _ _ _ _ q165 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                              have q167 := Oom.fuse_pos _ _ _ _ _ _ q166 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q164
                                                              have q168 := Oom.fuse_neg _ _ _ _ _ _ q67 rfl rfl rfl false false q167
                                                              have q169 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q60 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q168
                                                              have q170 := Oom.fuse_cancel _ _ _ _ _ _ q17 q60 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                              have q172 := Oom.fuse_pos _ _ _ _ _ _ q171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q169)
                                                              have q173 := Oom.fuse_left _ _ _ _ _ _ q10 q60 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.ofNat 0)
                                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q66
                                                              have q176 := Oom.fuse_neg _ _ _ _ _ _ q175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q172
                                                              have q177 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q62 q176)
                                                              have q178 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000)
                                                                (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                              have q179 := Oom.fuse_cancel _ _ _ _ _ _ q178 q11 (Int.negSucc 1999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q180 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                              have q181 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.negSucc 0)
                                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q180
                                                              have q182 := Oom.fuse_pos _ _ _ _ _ _ q181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q177
                                                              have q183 := Oom.fuse_cancel _ _ _ _ _ _ q12 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q184 := Oom.fuse_both _ _ _ _ _ _ q183 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                              have q185 := Oom.fuse_neg _ _ _ _ _ _ q184 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q182
                                                              have q189 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.negSucc 1999) (Int.ofNat 2000) rfl
                                                              have q190 := Oom.fuse_left _ _ _ _ _ _ q189 (Oom.L (L c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q191 := Oom.fuse_cancel _ _ _ _ _ _ q190 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q192 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q195 := fun (q193 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (L c)) (Oom.dot (Int.negSucc 0) q41 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                                (Oom.eq_le _ (L c) (@Eq.refl ℕ (2 ^ q2 :))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q41 _ _ _ rfl) q193)
                                                              have q198 := fun (q196 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q32 (Oom.dot (Int.negSucc 0) q25 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ q2
                                                                (@Eq.refl ℕ (shield 2000 * c.dp))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q25 q32 _ _ rfl) q196)
                                                              have q199 := Oom.fuse_cancel _ _ _ _ _ _ q17 q11 (Int.ofNat 2000) (Int.negSucc 1999) rfl
                                                              have q200 := Oom.fuse_cancel _ _ _ _ _ _ q199 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q201 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q202 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 2000 * c.dp)) _ (shield_eq 2000)
                                                              have q203 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q25 (Oom.dot (Int.negSucc 1999) q11 Oom.dotZ))) q202
                                                              have q204 := Oom.fuse_pos _ _ _ _ _ _ q201 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q203
                                                              have q205 := Oom.fuse_left _ _ _ _ _ _ q189 q25 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q206 := Oom.fuse_cancel _ _ _ _ _ _ q205 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q207 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q208 := Oom.fuse_neg _ _ _ _ _ _ q207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q204
                                                              have q209 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q198 q208)
                                                              have q210 := Oom.fuse_cancel _ _ _ _ _ _ q199 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q211 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q212 := Oom.fuse_pos _ _ _ _ _ _ q211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q209
                                                              have q213 := Oom.fuse_left _ _ _ _ _ _ q189 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q214 := Oom.fuse_cancel _ _ _ _ _ _ q213 q41 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q216 := Oom.fuse_neg _ _ _ _ _ _ q215 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q212
                                                              have q217 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q41 (Oom.dot (Int.negSucc 0) q32 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _
                                                                (@Eq.refl ℕ (2 ^ q2 :))) q216
                                                              have q218 := Oom.fuse_cancel _ _ _ _ _ _ q199 q41 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q220 := Oom.fuse_pos _ _ _ _ _ _ q219 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q217)
                                                              have q221 := Oom.fuse_left _ _ _ _ _ _ q189 q41 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                              have q222 := Oom.fuse_cancel _ _ _ _ _ _ q221 (Oom.L (L c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                              have q223 := Oom.fuse_both _ _ _ _ _ _ q222 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                              have q224 := Oom.fuse_neg _ _ _ _ _ _ q223 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q220
                                                              have q225 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q195 q224)
                                                              have q226 := Oom.fuse_cancel _ _ _ _ _ _ q199 (Oom.L (L c)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q228 := Oom.fuse_pos _ _ _ _ _ _ q227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q225
                                                              have q229 := Oom.fuse_neg _ _ _ _ _ _ q192 rfl rfl rfl true true q228
                                                              have q231 := Oom.fuse_cancel _ _ _ _ _ _ q199 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                              have q232 := Oom.fuse_both _ _ _ _ _ _ q231 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                              have q234 := fun (q1 : Nat.lt (L c) q3) => have q188 := (fun (q186 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) (Oom.L
                                                                (L c)) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q5 _ _ rfl) q186) :); have q230 := (Oom.FM.Forward.toHolds _ _
                                                                (Oom.FM.Forward.lift1 _ _ q188 q229) :); have q233 := (Oom.fuse_pos _ _ _ _ _ _ q232 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                (@Eq.refl Bool true) false _ Oom.miss_zero q230 :); (Oom.FM.Forward.lift2 _ _ _ q9 q58 q185 q233 :)
                                                              exact Nat.le_of_not_gt q234))
    exact h.map (fun z => (Seed.blockEquiv c z).val)

/-- Gate from row input. -/
def gate (y : Inbox c) :=
  k.s.gate (k.s.o.see (y (w.ports.number main)) i)

lemma gate_read : Read (w.gate k i) (fun _ => word c) :=
  (k.s.o.read _ _).map _

/-- Cable offset from index file. -/
def start (p : f.Side) (y : Inbox c) :=
  (dec f (k.s.o.see (y (w.ports.number (index p))) (w.turn p + i)) p.1).val

/-- Read bit on arc. -/
def stripBit (p : f.Side) (y : Inbox c) (n : ℕ) :=
  y (w.ports.number (plug p (part c n))) (pin c n)

/-- Read variable-width payload on arc. -/
def strip (p : f.Side) (begin length : ℕ) (y : Inbox c) :=
  Ribbon.parse length (fun j => w.stripBit p y (begin + j))

lemma strip_read (p : f.Side) (begin length : ℕ) :
    Read (w.strip p begin length) (fun _ => length) := by
  have h : Read (fun y (i : Fin length) => w.stripBit p y (begin + i.val)) (fun _ => length) :=
    (Read.array (fun _ => Read.bit _ _)).le (fun _ => by (set_option backward.isDefEq.respectTransparency false in
                                                          let q3 := Oom.L (Nat.card (Fin length) * 1)
                                                          have q5 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card (Fin length) * 1))
                                                          have q7 := fun (q2 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3 (Oom.dot (Int.ofNat 1) (Oom.L 1) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card
                                                            (Fin length))) Oom.dotZ))))) (q4 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3 Oom.dotZ))) => And.left q5 (@Oom.Order.restore _ _ _ _
                                                            (@Oom.Order.ins _ q3 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q2) q4
                                                          have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                          have q9 := Oom.fuse_right _ _ _ _ _ _ q8 (Oom.L length) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q10 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L (Nat.card (Fin length))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q11 := Oom.fuse_left _ _ _ _ _ _ q10 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q14 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                          have q15 := Oom.fuse_left _ _ _ _ _ _ q14 (Oom.L length) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q16 := Oom.fuse_left _ _ _ _ _ _ q15 (Oom.L (Nat.card (Fin length))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                          have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q19 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin length))
                                                          have q20 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin length))) (Oom.dot (Int.ofNat 1) (Oom.L length) Oom.dotZ))) q19
                                                          have q21 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L length) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.L (Nat.card (Fin length))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q23 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q24 := Oom.fuse_pos _ _ _ _ _ _ q23 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q20
                                                          have q25 := Oom.fuse_pos _ _ _ _ _ _ q18 rfl rfl rfl true _ q24 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                                                          have q26 := Oom.fuse_neg _ _ _ _ _ _ q13 rfl rfl rfl false false q25
                                                          have q27 := Oom.fuse_cancel _ _ _ _ _ _ q9 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                          have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                          have q29 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                          have q30 := Oom.fuse_pos _ _ _ _ _ _ q29 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base length))
                                                          have q31 := Oom.fuse_neg _ _ _ _ _ _ q28 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q30
                                                          have q35 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L length) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                          have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                          have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                          have q39 := fun (q1 : Nat.lt length (Nat.card (Fin length) * 1)) => have q34 := (fun (q32 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3 (Oom.dot
                                                            (Int.negSucc 0) (Oom.L length) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q3 _ _ rfl) q32) :);
                                                            have q38 := (Oom.fuse_pos _ _ _ _ _ _ q37 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q34) :);
                                                            (Oom.FM.Forward.lift2 _ _ _ q7 q26 q31 q38 :)
                                                          exact Nat.le_of_not_gt q39))
  exact h.map (fun z => (Ribbon.codec length z).val)

/-- Incident cable value. -/
def feed (y : Inbox c) (p : f.Side) :=
  w.strip p (w.start k i p y) ((w.gate k i y).w p) y

lemma feed_read (p : f.Side) : Read (fun y => w.feed k i y p)
    (fun y => word c + word c + (w.gate k i y).w p) :=
  have h : Read (w.start k i p) (fun _ => word c) :=
    (k.s.o.read _ _).map (fun z => (dec f z p.1).val)
  (h.pair (w.gate_read k i)).bind (fun z => w.strip_read p z.1 (z.2.w p))

/-- Sign by local reads. -/
def sign (y : Inbox c) :=
  SignType.sign ((w.gate k i y).sign (w.letter i y) (w.feed k i y))

/-- Total exterior charge this lane. -/
def extTime := ∑ j, w.letterTime i j

/-- Time charged: metadata budget + exterior time + widths. -/
def time (y : Inbox c) :=
  probe c + w.extTime i + ∑ p, (w.gate k i y).w p

lemma sign_read : Read (w.sign k i) (w.time k i) :=
  ((((w.gate_read k i).pair (Read.pi (w.letter_read i))).pair
    (Read.pi (w.feed_read k i))).map
      (fun z => SignType.sign (z.1.1.sign z.1.2 z.2))).le fun y => by
        rw [time, extTime, sum_add_distrib]
        have : word c + (∑ _ : f.Side, (word c + word c)) ≤ probe c := by (set_option backward.isDefEq.respectTransparency false in
                                                                           let q2 := word c
                                                                           let q3 := q2 + q2
                                                                           let q4 := ∑ x : f.D.ty × Bool, q3
                                                                           let q5 := q2 + q4
                                                                           have q6 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
                                                                           have q7 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                           let q8 := Oom.V c.M
                                                                           have q9 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           let q10 := Oom.V c.dp
                                                                           have q11 := Oom.fuse_right _ _ _ _ _ _ q9 q10 (Int.ofNat 128) (Int.negSucc 127) rfl
                                                                           let q12 := Oom.L q2
                                                                           have q13 := Oom.fuse_left _ _ _ _ _ _ q11 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           let q14 := Oom.L q5
                                                                           have q15 := Oom.fuse_cancel _ _ _ _ _ _ q13 q14 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) rfl
                                                                           have q17 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                           have q18 := Oom.fuse_left _ _ _ _ _ _ q17 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q10 (Int.negSucc 127) (Int.ofNat 128) rfl
                                                                           have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                                                                           have q22 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000002)
                                                                           have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.negSucc 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                           have q27 := fun (q25 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) (Oom.V
                                                                             (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q8 _ _ rfl) q25)
                                                                           have q28 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                                           have q29 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ))
                                                                             (And.right q28)
                                                                           have q30 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                           have q32 := Oom.fuse_pos _ _ _ _ _ _ q31 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q29
                                                                           have q33 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ
                                                                             (Int.ofNat 1000000000000000000))
                                                                           have q36 := Oom.fuse_neg _ _ _ _ _ _ q35 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q32
                                                                           have q37 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q27 q36)
                                                                           have q38 := Oom.fuse_pos _ _ _ _ _ _ q24 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q37
                                                                           have q39 := Oom.Laws.L_leRow _ _ (Oom.eq_le q2 _ (@Eq.refl ℕ (c.p ^ shield 128 :)))
                                                                           have q40 := Oom.fuse_right _ _ _ _ _ _ q7 q10 (Int.ofNat 128) (Int.negSucc 127) rfl
                                                                           let q41 := Oom.L (c.p ^ shield 128)
                                                                           have q42 := Oom.fuse_left _ _ _ _ _ _ q40 q41 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q43 := Oom.fuse_cancel _ _ _ _ _ _ q42 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q45 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 128 :)) _ (shield_eq 128) (@Eq.refl Bool true)
                                                                           have q46 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 128)
                                                                           have q47 := Oom.fuse_right _ _ _ _ _ _ q46 q10 (Int.ofNat 128) (Int.negSucc 0) rfl
                                                                           let q48 := Oom.L c.p
                                                                           have q49 := Oom.fuse_left _ _ _ _ _ _ q47 q48 (Int.ofNat 128) (Int.ofNat 1) rfl
                                                                           have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q41 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q52 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                                                           have q53 := Oom.fuse_right _ _ _ _ _ _ q7 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           let q54 := Oom.L (2 ^ c.dp)
                                                                           have q55 := Oom.fuse_left _ _ _ _ _ _ q53 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 q48 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q58 := Oom.fuse_cancel _ _ _ _ _ _ q17 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 q54 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q61 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                                                           have q62 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q54 (Oom.dot (Int.ofNat 1) q10 Oom.dotZ))) q61
                                                                           have q63 := Oom.fuse_pos _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q62
                                                                           have q64 := Oom.fuse_neg _ _ _ _ _ _ q57 rfl rfl rfl false false q63
                                                                           have q65 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q48 (Oom.dot (Int.ofNat 1) q54 Oom.dotZ)))) _ q52 q64
                                                                           have q66 := Oom.fuse_cancel _ _ _ _ _ _ q58 q48 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q68 := Oom.fuse_pos _ _ _ _ _ _ q67 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q65)
                                                                           have q69 := Oom.fuse_neg _ _ _ _ _ _ q51 rfl rfl rfl false false q68
                                                                           have q70 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128) (Int.ofNat 1)
                                                                           have q71 := Oom.fuse_right _ _ _ _ _ _ q70 q8 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                             (Int.negSucc 127999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                                           have q72 := Oom.fuse_cancel _ _ _ _ _ _ q71 q10 (Int.negSucc 127) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q74 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                             (Int.ofNat 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                           have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 q8 (Int.negSucc 127999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                             (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q76 := @Eq.refl ℤ (Int.negSucc 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                           have q77 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q76
                                                                           have q78 := Oom.fuse_pos _ _ _ _ _ _ q77 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q37
                                                                           let q80 := Oom.V (shield 1000000000000000000 * c.S)
                                                                           have q82 := fun (q79 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) q80 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                             (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q80 q10 _ _ rfl) q79)
                                                                           have q83 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                                           have q84 := Oom.fuse_left _ _ _ _ _ _ q83 q80 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q10 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q87 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                                           have q88 := Oom.fuse_right _ _ _ _ _ _ q87 q8 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                                           have q89 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                                                           have q90 := Oom.fuse_cancel _ _ _ _ _ _ q89 q80 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           let q93 := Oom.V (shield 1000000000000000000 * c.dS)
                                                                           have q95 := fun (q92 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q93 Oom.dotZ)))) =>
                                                                             Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q93 _ _ _ rfl) q92)
                                                                           have q96 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                                                           have q97 := Oom.fuse_left _ _ _ _ _ _ q96 q93 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q98 := Oom.fuse_cancel _ _ _ _ _ _ q97 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q100 := Oom.fuse_right _ _ _ _ _ _ q87 q8 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                                                           have q101 := Oom.fuse_left _ _ _ _ _ _ q100 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                                                           have q102 := Oom.fuse_cancel _ _ _ _ _ _ q101 q93 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           let q105 := Oom.V (shield 1000000000000000000 * c.R)
                                                                           have q107 := fun (q104 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q105 Oom.dotZ)))) =>
                                                                             Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q105 _ _ _ rfl) q104)
                                                                           have q108 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                                                           have q109 := Oom.fuse_left _ _ _ _ _ _ q108 q105 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q110 := Oom.fuse_cancel _ _ _ _ _ _ q109 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q112 := Oom.fuse_right _ _ _ _ _ _ q87 q8 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                             (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                                           have q113 := Oom.fuse_left _ _ _ _ _ _ q112 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                                                           have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q105 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           let q117 := Oom.V (shield 1000000000000000000 * c.R0)
                                                                           have q119 := fun (q116 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q117 Oom.dotZ)))) =>
                                                                             Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q117 _ _ _ rfl) q116)
                                                                           have q120 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                                           have q121 := Oom.fuse_left _ _ _ _ _ _ q120 q117 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q122 := Oom.fuse_cancel _ _ _ _ _ _ q121 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q124 := Oom.fuse_right _ _ _ _ _ _ q87 q8 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                           have q125 := Oom.fuse_left _ _ _ _ _ _ q124 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                           have q126 := Oom.fuse_cancel _ _ _ _ _ _ q125 q117 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           let q129 := Oom.V (shield 1000000000000000000 * c.M)
                                                                           have q131 := fun (q128 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q129 Oom.dotZ)))) =>
                                                                             Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q129 _ _ _ rfl) q128)
                                                                           have q132 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                           have q133 := Oom.fuse_left _ _ _ _ _ _ q132 q129 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q134 := Oom.fuse_cancel _ _ _ _ _ _ q133 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q136 := Oom.fuse_cancel _ _ _ _ _ _ q17 q8 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                                           have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 q129 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q139 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q129 (Oom.dot (Int.negSucc 999999999999999999) q8 Oom.dotZ)))
                                                                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                                           have q140 := Oom.fuse_pos _ _ _ _ _ _ q138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q139
                                                                           have q141 := Oom.fuse_neg _ _ _ _ _ _ q135 rfl rfl rfl false false q140
                                                                           have q142 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q131 q141)
                                                                           have q143 := Oom.fuse_cancel _ _ _ _ _ _ q136 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q145 := Oom.fuse_pos _ _ _ _ _ _ q144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q142
                                                                           have q146 := Oom.fuse_neg _ _ _ _ _ _ q127 rfl rfl rfl false false q145
                                                                           have q147 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q117 (Oom.dot (Int.negSucc 999999999999999999)
                                                                             (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q146
                                                                           have q148 := Oom.fuse_cancel _ _ _ _ _ _ q17 q8 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                                           have q149 := Oom.fuse_cancel _ _ _ _ _ _ q148 q117 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q150 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q151 := Oom.fuse_pos _ _ _ _ _ _ q150 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q147)
                                                                           have q152 := Oom.fuse_neg _ _ _ _ _ _ q123 rfl rfl rfl false false q151
                                                                           have q153 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q119 q152)
                                                                           have q154 := Oom.fuse_cancel _ _ _ _ _ _ q148 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q156 := Oom.fuse_pos _ _ _ _ _ _ q155 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q153
                                                                           have q157 := Oom.fuse_neg _ _ _ _ _ _ q115 rfl rfl rfl false false q156
                                                                           have q158 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q105 (Oom.dot (Int.negSucc 999999999999999999)
                                                                             (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q157
                                                                           have q159 := Oom.fuse_cancel _ _ _ _ _ _ q17 q8 (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                                           have q160 := Oom.fuse_cancel _ _ _ _ _ _ q159 q105 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q162 := Oom.fuse_pos _ _ _ _ _ _ q161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q158)
                                                                           have q163 := Oom.fuse_neg _ _ _ _ _ _ q111 rfl rfl rfl false false q162
                                                                           have q164 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q107 q163)
                                                                           have q165 := Oom.fuse_cancel _ _ _ _ _ _ q159 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q166 := Oom.fuse_both _ _ _ _ _ _ q165 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q167 := Oom.fuse_pos _ _ _ _ _ _ q166 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q164
                                                                           have q168 := Oom.fuse_neg _ _ _ _ _ _ q103 rfl rfl rfl false false q167
                                                                           have q169 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q93 (Oom.dot (Int.negSucc 999999999999999999)
                                                                             (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q168
                                                                           have q170 := Oom.fuse_cancel _ _ _ _ _ _ q17 q8 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                                           have q171 := Oom.fuse_cancel _ _ _ _ _ _ q170 q93 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q173 := Oom.fuse_pos _ _ _ _ _ _ q172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q169)
                                                                           have q174 := Oom.fuse_neg _ _ _ _ _ _ q99 rfl rfl rfl false false q173
                                                                           have q175 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q95 q174)
                                                                           have q176 := Oom.fuse_cancel _ _ _ _ _ _ q170 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q178 := Oom.fuse_pos _ _ _ _ _ _ q177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q175
                                                                           have q179 := Oom.fuse_neg _ _ _ _ _ _ q91 rfl rfl rfl false false q178
                                                                           have q180 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q80 (Oom.dot (Int.negSucc 999999999999999999)
                                                                             (Oom.V c.S) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q179
                                                                           have q181 := Oom.fuse_cancel _ _ _ _ _ _ q17 q8 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                                           have q182 := Oom.fuse_cancel _ _ _ _ _ _ q181 q80 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q184 := Oom.fuse_pos _ _ _ _ _ _ q183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q180)
                                                                           have q185 := Oom.fuse_neg _ _ _ _ _ _ q86 rfl rfl rfl false false q184
                                                                           have q186 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q82 q185)
                                                                           have q187 := Oom.fuse_pos _ _ _ _ _ _ q73 rfl rfl rfl true _ q78 q186
                                                                           have q188 := Oom.fuse_cancel _ _ _ _ _ _ q40 q41 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q189 := Oom.fuse_both _ _ _ _ _ _ q188 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                           have q190 := Oom.fuse_neg _ _ _ _ _ _ q189 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q187
                                                                           have q191 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q41 (Oom.dot (Int.ofNat 128) q48 Oom.dotZ))))
                                                                             (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q41 Oom.dotZ))) _ q45 q69 q190
                                                                           have q192 := Oom.fuse_cancel _ _ _ _ _ _ q17 q10 (Int.negSucc 127) (Int.ofNat 128) rfl
                                                                           have q193 := Oom.fuse_cancel _ _ _ _ _ _ q192 q41 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q195 := Oom.fuse_pos _ _ _ _ _ _ q194 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q191)
                                                                           have q196 := Oom.fuse_neg _ _ _ _ _ _ q44 rfl rfl rfl false false q195
                                                                           have q197 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.ofNat 1) q41 Oom.dotZ)))) _ q39 q196
                                                                           have q198 := Oom.fuse_pos _ _ _ _ _ _ q21 rfl rfl rfl true _ q38 (Oom.FM.Forward.toHolds _ _ q197)
                                                                           have q199 := Oom.fuse_neg _ _ _ _ _ _ q16 rfl rfl rfl false false q198
                                                                           have q200 := Oom.fuse_cancel _ _ _ _ _ _ q17 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 q10 (Int.negSucc 127) (Int.ofNat 128) rfl
                                                                           let q202 := Oom.L q4
                                                                           have q203 := Oom.fuse_cancel _ _ _ _ _ _ q201 q202 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           let q206 := Nat.card (f.D.ty × Bool)
                                                                           let q207 := peak fun (x : f.D.ty × Bool) => q3
                                                                           let q208 := Oom.L (q206 * q207)
                                                                           let q209 := Oom.L q207
                                                                           let q210 := Oom.L q206
                                                                           have q213 := fun (q205 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q208 (Oom.dot (Int.ofNat 1) q209 (Oom.dot
                                                                             (Int.ofNat 1) q210 Oom.dotZ))))) (q211 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q208 Oom.dotZ))) => And.left
                                                                             (@Oom.Laws.L_mulRow_up q206 q207 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q208 _ _ _ (@Oom.Order.step _ _ q210 q209 _ _ rfl) rfl) q205) q211
                                                                           have q214 := Oom.fuse_left _ _ _ _ _ _ q11 q210 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q215 := Oom.fuse_left _ _ _ _ _ _ q214 q209 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                           have q216 := Oom.fuse_cancel _ _ _ _ _ _ q215 q208 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                           have q218 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_prod f.D.ty Bool))
                                                                           let q220 := Oom.L (Nat.card f.D.ty * Nat.card Bool)
                                                                           let q221 := Oom.L (Nat.card f.D.ty)
                                                                           have q223 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card f.D.ty * Nat.card Bool))
                                                                           have q225 := fun (q219 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q220 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) (Oom.dot
                                                                             (Int.ofNat 1) q221 Oom.dotZ))))) (q222 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q220 Oom.dotZ))) => And.left q223
                                                                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q220 _ _ _ (@Oom.Order.step _ _ q221 _ _ _ rfl) rfl) q219) q222
                                                                           have q226 := Oom.fuse_left _ _ _ _ _ _ q9 q221 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q227 := Oom.fuse_left _ _ _ _ _ _ q226 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q228 := Oom.fuse_cancel _ _ _ _ _ _ q227 q220 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           let q230 := Oom.L (2 ^ c.M)
                                                                           have q231 := Oom.fuse_left _ _ _ _ _ _ q9 q230 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q232 := Oom.fuse_cancel _ _ _ _ _ _ q231 (Oom.L c.M) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q234 := Oom.fuse_cancel _ _ _ _ _ _ q200 q230 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q236 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M :))
                                                                           have q237 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q230 (Oom.dot (Int.ofNat 1) q8 Oom.dotZ))) q236
                                                                           have q238 := Oom.fuse_pos _ _ _ _ _ _ q235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q237
                                                                           have q239 := Oom.fuse_neg _ _ _ _ _ _ q233 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q238
                                                                           have q240 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.M) (Oom.dot (Int.ofNat 1) q230 Oom.dotZ)))) _
                                                                             (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q239
                                                                           have q241 := Oom.fuse_cancel _ _ _ _ _ _ q200 (Oom.L c.M) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q243 := Oom.fuse_pos _ _ _ _ _ _ q242 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q240)
                                                                           have q244 := Oom.fuse_left _ _ _ _ _ _ q9 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 q221 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q247 := Oom.fuse_neg _ _ _ _ _ _ q246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q243
                                                                           have q248 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q221 (Oom.dot (Int.ofNat 1) (Oom.L c.M) Oom.dotZ)))) _
                                                                             (Oom.Laws.L_leRow _ _ (@Format.dirs c f)) q247
                                                                           have q249 := Oom.fuse_cancel _ _ _ _ _ _ q200 q221 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q250 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q251 := Oom.fuse_pos _ _ _ _ _ _ q250 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q248)
                                                                           have q252 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ Oom.card_bool)
                                                                           have q253 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q254 := Oom.fuse_cancel _ _ _ _ _ _ q253 (Oom.L (Nat.card Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q255 := Oom.fuse_both _ _ _ _ _ _ q254 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q256 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                           have q258 := Oom.fuse_pos _ _ _ _ _ _ q257 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
                                                                           have q259 := Oom.fuse_neg _ _ _ _ _ _ q255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q258
                                                                           have q260 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) (Oom.dot (Int.ofNat 1)
                                                                             (Oom.L 2) Oom.dotZ)))) _ q252 q259
                                                                           have q261 := Oom.fuse_left _ _ _ _ _ _ q18 q221 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q262 := Oom.fuse_cancel _ _ _ _ _ _ q261 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q264 := Oom.fuse_pos _ _ _ _ _ _ q263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q251 (Oom.FM.Forward.toHolds _ _ q260)
                                                                           have q265 := Oom.fuse_neg _ _ _ _ _ _ q229 rfl rfl rfl false false q264
                                                                           have q266 := Oom.FM.Forward.lift2 _ _ _ q225 q265 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q9 q220 _ _ (@Eq.refl ℤ
                                                                             (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q38)
                                                                           have q267 := Oom.fuse_cancel _ _ _ _ _ _ q200 q220 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q268 := Oom.fuse_both _ _ _ _ _ _ q267 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                           have q269 := Oom.fuse_pos _ _ _ _ _ _ q268 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q266)
                                                                           have q270 := Oom.fuse_left _ _ _ _ _ _ q9 q220 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q271 := Oom.fuse_cancel _ _ _ _ _ _ q270 q210 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q272 := Oom.fuse_both _ _ _ _ _ _ q271 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q273 := Oom.fuse_neg _ _ _ _ _ _ q272 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q269
                                                                           have q274 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q210 (Oom.dot (Int.ofNat 1) q220 Oom.dotZ)))) _ q218 q273
                                                                           have q275 := Oom.fuse_cancel _ _ _ _ _ _ q200 q210 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                           have q277 := Oom.fuse_pos _ _ _ _ _ _ q276 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q274)
                                                                           have q279 := peak_le (fun (q278 : f.D.ty × Bool) => Nat.le_refl q3)
                                                                           have q280 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q3))
                                                                           have q281 := Oom.fuse_left _ _ _ _ _ _ q40 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           let q282 := Oom.L q3
                                                                           have q283 := Oom.fuse_cancel _ _ _ _ _ _ q281 q282 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q285 := Oom.fuse_cancel _ _ _ _ _ _ q192 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q286 := Oom.fuse_both _ _ _ _ _ _ q285 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q287 := Oom.fuse_pos _ _ _ _ _ _ q286 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q197)
                                                                           have q288 := Oom.fuse_neg _ _ _ _ _ _ q284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q287
                                                                           let q289 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q282 (Oom.dot (Int.ofNat 1) q12 Oom.dotZ))
                                                                           have q290 := Oom.FM.Forward.lift2 (Oom.Miss false q289) (Oom.Miss false q289) _ q280 q288 q288
                                                                           have q291 := Oom.fuse_cancel _ _ _ _ _ _ q192 q282 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                                           have q293 := Oom.fuse_pos _ _ _ _ _ _ q292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q290)
                                                                           have q294 := Oom.fuse_left _ _ _ _ _ _ q40 q282 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q295 := Oom.fuse_cancel _ _ _ _ _ _ q294 q209 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q297 := Oom.fuse_neg _ _ _ _ _ _ q296 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q293
                                                                           have q298 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q209 (Oom.dot (Int.ofNat 1) q282 Oom.dotZ)))) _
                                                                             (Oom.Laws.L_leRow _ _ q279) q297
                                                                           have q299 := Oom.fuse_left _ _ _ _ _ _ q19 q210 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q300 := Oom.fuse_cancel _ _ _ _ _ _ q299 q209 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q301 := Oom.fuse_both _ _ _ _ _ _ q300 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                           have q302 := Oom.fuse_pos _ _ _ _ _ _ q301 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q277 (Oom.FM.Forward.toHolds _ _ q298)
                                                                           have q303 := Oom.fuse_neg _ _ _ _ _ _ q217 rfl rfl rfl false false q302
                                                                           have q304 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 128) (Int.ofNat 3)
                                                                           have q305 := Oom.fuse_both _ _ _ _ _ _ q304 q8 (Int.negSucc 0)
                                                                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                             (Int.negSucc 42666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666) rfl
                                                                           have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 q10 (Int.negSucc 127) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q307 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 2))
                                                                           have q308 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 42666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
                                                                             (Int.ofNat 42666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667000000000000000001)
                                                                           have q309 := Oom.fuse_cancel _ _ _ _ _ _ q308 q8 (Int.negSucc 42666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666)
                                                                             (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q310 := @Eq.refl ℤ (Int.negSucc 42666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667000000000000000000)
                                                                           have q311 := Oom.fuse_both _ _ _ _ _ _ q309 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q310
                                                                           have q312 := Oom.fuse_pos _ _ _ _ _ _ q311 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q37
                                                                           have q313 := Oom.fuse_pos _ _ _ _ _ _ q307 rfl rfl rfl true _ q312 q186
                                                                           have q314 := Oom.fuse_cancel _ _ _ _ _ _ q11 q208 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q315 := Oom.fuse_both _ _ _ _ _ _ q314 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                                                           have q316 := Oom.fuse_neg _ _ _ _ _ _ q315 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q313
                                                                           have q317 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q213 q303 q316)
                                                                           have q318 := Oom.fuse_cancel _ _ _ _ _ _ q201 q208 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q319 := Oom.fuse_both _ _ _ _ _ _ q318 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q320 := Oom.fuse_pos _ _ _ _ _ _ q319 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q317
                                                                           have q321 := Oom.fuse_left _ _ _ _ _ _ q11 q208 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q322 := Oom.fuse_cancel _ _ _ _ _ _ q321 q202 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q323 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                           have q324 := Oom.fuse_neg _ _ _ _ _ _ q323 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q320
                                                                           have q325 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q202 (Oom.dot (Int.ofNat 1) q208 Oom.dotZ)))) _
                                                                             (@Oom.Laws.L_leRow q4 _ (@Oom.sum_bound _ _ _)) q324
                                                                           have q326 := Oom.fuse_pos _ _ _ _ _ _ q204 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q325)
                                                                           have q327 := Oom.fuse_left _ _ _ _ _ _ q11 q202 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q328 := Oom.fuse_cancel _ _ _ _ _ _ q327 q14 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q329 := Oom.fuse_both _ _ _ _ _ _ q328 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                                                           have q330 := Oom.fuse_neg _ _ _ _ _ _ q329 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q326
                                                                           have q331 := Oom.fuse_left _ _ _ _ _ _ q17 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q332 := Oom.fuse_both _ _ _ _ _ _ q331 q10 (Int.ofNat 128) (Int.negSucc 255) (Int.negSucc 127) rfl
                                                                           have q333 := Oom.fuse_cancel _ _ _ _ _ _ q332 q14 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q334 := Oom.fuse_both _ _ _ _ _ _ q333 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                                           have q335 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 127999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                             (Int.ofNat 127999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999999999999999997)
                                                                           have q336 := Oom.fuse_cancel _ _ _ _ _ _ q335 q8 (Int.negSucc 127999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998)
                                                                             (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q337 := @Eq.refl ℤ (Int.negSucc 127999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999999999999999996)
                                                                           have q338 := Oom.fuse_both _ _ _ _ _ _ q336 Oom.dotU (Int.ofNat 3) (Int.negSucc 999999999999999999) (Int.negSucc 0) q337
                                                                           have q339 := Oom.fuse_pos _ _ _ _ _ _ q338 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q37
                                                                           have q340 := Oom.fuse_both _ _ _ _ _ _ q70 q8 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                             (Int.negSucc 127999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998) rfl
                                                                           have q341 := Oom.fuse_cancel _ _ _ _ _ _ q340 q10 (Int.negSucc 127) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q342 := Oom.fuse_both _ _ _ _ _ _ q341 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                                           have q343 := Oom.fuse_pos _ _ _ _ _ _ q342 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q339 q186
                                                                           let q345 := Oom.L (probe c)
                                                                           have q348 := Oom.fuse_right _ _ _ _ _ _ q7 q10 (Int.negSucc 255) (Int.ofNat 256) rfl
                                                                           have q349 := Oom.fuse_left _ _ _ _ _ _ q348 q345 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q350 := Oom.fuse_cancel _ _ _ _ _ _ q349 q14 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q351 := Oom.fuse_both _ _ _ _ _ _ q350 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           let q353 := Oom.L (c.p ^ shield 256)
                                                                           have q354 := Oom.eq_le _ (probe c) (@Eq.refl ℕ (c.p ^ shield 256 :))
                                                                           have q356 := fun (q352 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q345 (Oom.dot (Int.negSucc 0) q353 Oom.dotZ)))) =>
                                                                             Oom.Laws.L_leRow _ _ q354 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q353 q345 _ _ rfl) q352)
                                                                           have q357 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 256 :)) _ (shield_eq 256) (@Eq.refl Bool true)
                                                                           have q358 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 256)
                                                                           have q359 := Oom.fuse_right _ _ _ _ _ _ q358 q10 (Int.negSucc 255) (Int.ofNat 1) rfl
                                                                           have q360 := Oom.fuse_left _ _ _ _ _ _ q359 q48 (Int.negSucc 255) (Int.negSucc 0) rfl
                                                                           have q361 := Oom.fuse_cancel _ _ _ _ _ _ q360 q353 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q362 := Oom.fuse_both _ _ _ _ _ _ q361 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q365 := fun (q363 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q48 (Oom.dot (Int.negSucc 0) q54 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                                             (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q54 q48 _ _ rfl) q363)
                                                                           have q366 := Oom.fuse_right _ _ _ _ _ _ q7 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q367 := Oom.fuse_left _ _ _ _ _ _ q366 q54 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q368 := Oom.fuse_cancel _ _ _ _ _ _ q367 q48 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q369 := Oom.fuse_both _ _ _ _ _ _ q368 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q370 := Oom.fuse_cancel _ _ _ _ _ _ q17 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                           have q371 := Oom.fuse_cancel _ _ _ _ _ _ q370 q54 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q372 := Oom.fuse_both _ _ _ _ _ _ q371 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q373 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                                                           have q374 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q54 (Oom.dot (Int.negSucc 0) q10 Oom.dotZ))) q373
                                                                           have q375 := Oom.fuse_pos _ _ _ _ _ _ q372 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q374
                                                                           have q376 := Oom.fuse_neg _ _ _ _ _ _ q369 rfl rfl rfl false false q375
                                                                           have q377 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q365 q376)
                                                                           have q378 := Oom.fuse_cancel _ _ _ _ _ _ q370 q48 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q379 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q380 := Oom.fuse_pos _ _ _ _ _ _ q379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q377
                                                                           have q381 := Oom.fuse_neg _ _ _ _ _ _ q362 rfl rfl rfl false false q380
                                                                           have q382 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q353 (Oom.dot (Int.negSucc 255) q48 Oom.dotZ)))) _ q357 q381
                                                                           have q383 := Oom.fuse_cancel _ _ _ _ _ _ q17 q10 (Int.ofNat 256) (Int.negSucc 255) rfl
                                                                           have q384 := Oom.fuse_cancel _ _ _ _ _ _ q383 q353 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q385 := Oom.fuse_both _ _ _ _ _ _ q384 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q386 := Oom.fuse_pos _ _ _ _ _ _ q385 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q382)
                                                                           have q387 := Oom.fuse_left _ _ _ _ _ _ q348 q353 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                           have q388 := Oom.fuse_cancel _ _ _ _ _ _ q387 q345 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                           have q389 := Oom.fuse_both _ _ _ _ _ _ q388 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                           have q390 := Oom.fuse_neg _ _ _ _ _ _ q389 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q386
                                                                           have q391 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q356 q390)
                                                                           have q392 := Oom.fuse_cancel _ _ _ _ _ _ q383 q345 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                           have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                           have q394 := Oom.fuse_pos _ _ _ _ _ _ q393 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q391
                                                                           have q395 := Oom.fuse_neg _ _ _ _ _ _ q351 rfl rfl rfl true true q394
                                                                           have q399 := fun (q1 : Nat.lt (probe c) q5) => have q347 := (fun (q344 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q14 (Oom.dot
                                                                             (Int.negSucc 0) q345 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q345 q14 _ _ rfl) q344) :);
                                                                             have q396 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q347 q395) :); have q397 := (Oom.fuse_pos _ _ _ _ _ _ q334 rfl rfl rfl false _ q343 q396 :);
                                                                             (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q14 (Oom.dot (Int.ofNat 1) q12 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                                                (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q14 (Oom.dot (Int.ofNat 1) q202 Oom.dotZ)))) _ q6 q199 q330 q397 :)
                                                                           exact Nat.le_of_not_gt q399)
        rw [← add_assoc]
        exact Nat.add_le_add (by omega) le_rfl

lemma ext_time_le : w.extTime i ≤ c.p ^ ⌜2048⌝ := by
  unfold extTime letterTime; (set_option backward.isDefEq.respectTransparency false in
                              let q2 := c.p ^ shield 2048
                              let q3 := ∑ j, if Option.isSome (w.ext (i.1, j)) = true then L c else 0
                              have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                              let q5 := Oom.V c.dp
                              have q6 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.ofNat 2001) (Int.negSucc 2000) rfl
                              let q7 := peak fun j => if Option.isSome (w.ext (i.1, j)) = true then L c else 0
                              let q8 := Oom.L (Nat.card f.J.ty * q7)
                              have q9 := Oom.fuse_left _ _ _ _ _ _ q6 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                              let q10 := Oom.L q3
                              have q11 := Oom.fuse_cancel _ _ _ _ _ _ q9 q10 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                              have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q5 (Int.negSucc 2000) (Int.ofNat 2001) rfl
                              have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              let q18 := Oom.L q7
                              let q19 := Oom.L (Nat.card f.J.ty)
                              have q22 := fun (q17 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.ofNat 1) q18 (Oom.dot (Int.ofNat 1) q19 Oom.dotZ))))) (q20 : Oom.Miss false (Oom.dot
                                (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q7 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q8 _ _ _
                                (@Oom.Order.step _ _ q19 q18 _ _ rfl) rfl) q17) q20
                              have q23 := Oom.fuse_left _ _ _ _ _ _ q6 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q24 := Oom.fuse_left _ _ _ _ _ _ q23 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q8 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q27 := Oom.fuse_both _ _ _ _ _ _ q13 q5 (Int.negSucc 2000) (Int.ofNat 2000) (Int.negSucc 0) rfl
                              have q28 := Oom.fuse_left _ _ _ _ _ _ q27 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q18 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q31 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                              let q32 := Oom.L f.progress
                              have q33 := Oom.fuse_left _ _ _ _ _ _ q31 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q36 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                              have q37 := Oom.fuse_cancel _ _ _ _ _ _ q13 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                              let q38 := Oom.L (2 ^ c.dp)
                              have q39 := Oom.fuse_cancel _ _ _ _ _ _ q37 q38 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q41 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                              have q42 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q38 (Oom.dot (Int.ofNat 1) q5 Oom.dotZ))) q41
                              have q43 := Oom.fuse_pos _ _ _ _ _ _ q40 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q42
                              have q44 := Oom.fuse_left _ _ _ _ _ _ q31 q38 (Int.ofNat 1) (Int.ofNat 1) rfl
                              let q45 := Oom.L c.p
                              have q46 := Oom.fuse_cancel _ _ _ _ _ _ q44 q45 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q48 := Oom.fuse_neg _ _ _ _ _ _ q47 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q43
                              have q49 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q45 (Oom.dot (Int.ofNat 1) q38 Oom.dotZ)))) _ q36 q48
                              have q50 := Oom.fuse_cancel _ _ _ _ _ _ q37 q45 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q52 := Oom.fuse_pos _ _ _ _ _ _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q49)
                              have q53 := Oom.fuse_left _ _ _ _ _ _ q31 q45 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q56 := Oom.fuse_neg _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q52
                              have q57 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q32 (Oom.dot (Int.ofNat 1) q45 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Format.early c f)) q56
                              have q58 := Oom.fuse_cancel _ _ _ _ _ _ q37 q32 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q60 := Oom.fuse_pos _ _ _ _ _ _ q59 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q57)
                              have q61 := Oom.fuse_neg _ _ _ _ _ _ q35 rfl rfl rfl false false q60
                              have q62 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) q32 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Format.slots c f)) q61
                              have q63 := Oom.fuse_cancel _ _ _ _ _ _ q37 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q65 := Oom.fuse_pos _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q62)
                              have q68 := fun (q66 : f.J.ty) => have q67 := (@Oom.ite_up (Option.isSome (w.ext (i.1, q66)) = true) (instDecidableEqBool (Option.isSome (w.ext (i.1, q66))) true) (L c) 0 :); (Nat.le_trans q67 (Nat.le_refl (max
                                (L c) 0)) :)
                              have q69 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.ofNat 2000) (Int.negSucc 1999) rfl
                              let q70 := Oom.L (max (L c) 0)
                              have q71 := Oom.fuse_left _ _ _ _ _ _ q69 q70 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q72 := Oom.fuse_cancel _ _ _ _ _ _ q71 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q73 := Oom.fuse_both _ _ _ _ _ _ q72 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q74 := Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ (max (L c) 0))
                              have q75 := Oom.Laws.L_leRow _ _ (Oom.eq_le (L c) _ (@Eq.refl ℕ (2 ^ block c :)))
                              have q76 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ block c :))
                              have q77 := Oom.eq_le (block c) _ (@Eq.refl ℕ (shield 2000 * c.dp))
                              have q78 := Oom.fuse_cancel _ _ _ _ _ _ q13 q5 (Int.negSucc 1999) (Int.ofNat 2000) rfl
                              let q79 := Oom.V (shield 2000 * c.dp)
                              have q80 := Oom.fuse_cancel _ _ _ _ _ _ q78 q79 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q82 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (shield 2000 * c.dp)) _ (shield_eq 2000)
                              have q83 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q79 (Oom.dot (Int.ofNat 2000) q5 Oom.dotZ))) q82
                              have q84 := Oom.fuse_pos _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q83
                              have q85 := Oom.fuse_left _ _ _ _ _ _ q69 q79 (Int.ofNat 1) (Int.ofNat 1) rfl
                              let q86 := Oom.V (block c)
                              have q87 := Oom.fuse_cancel _ _ _ _ _ _ q85 q86 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q88 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q89 := Oom.fuse_neg _ _ _ _ _ _ q88 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q84
                              have q90 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q86 (Oom.dot (Int.ofNat 1) q79 Oom.dotZ)))) _ (Oom.Laws.V_le _ _ q77) q89
                              have q91 := Oom.fuse_cancel _ _ _ _ _ _ q78 q86 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q93 := Oom.fuse_pos _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q90)
                              have q94 := Oom.fuse_left _ _ _ _ _ _ q69 q86 (Int.ofNat 1) (Int.ofNat 1) rfl
                              let q95 := Oom.L (2 ^ block c)
                              have q96 := Oom.fuse_cancel _ _ _ _ _ _ q94 q95 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q98 := Oom.fuse_neg _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q93
                              have q99 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q95 (Oom.dot (Int.ofNat 1) q86 Oom.dotZ)))) _ q76 q98
                              have q100 := Oom.fuse_cancel _ _ _ _ _ _ q78 q95 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q102 := Oom.fuse_pos _ _ _ _ _ _ q101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q99)
                              have q103 := Oom.fuse_left _ _ _ _ _ _ q69 q95 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 (Oom.L (L c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q106 := Oom.fuse_neg _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q102
                              have q107 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (L c)) (Oom.dot (Int.ofNat 1) q95 Oom.dotZ)))) _ q75 q106
                              have q108 := Oom.fuse_cancel _ _ _ _ _ _ q78 (Oom.L (L c)) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q110 := Oom.fuse_pos _ _ _ _ _ _ q109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q107)
                              have q111 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.L (L c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q112 := Oom.fuse_cancel _ _ _ _ _ _ q111 q70 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q113 := Oom.fuse_both _ _ _ _ _ _ q112 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q114 := Oom.fuse_neg _ _ _ _ _ _ q113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q110
                              let q116 := Oom.V (shield 1000000000000000000 * c.S)
                              have q118 := fun (q115 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q116 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _
                                (@Oom.Order.step _ _ q116 q5 _ _ rfl) q115)
                              have q119 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                              have q120 := Oom.fuse_left _ _ _ _ _ _ q119 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                              have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 q116 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q122 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                              have q123 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q122
                              let q125 := Oom.V (shield 1000000000000000000 * c.dS)
                              have q127 := fun (q124 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q125 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q125 _ _ _ rfl) q124)
                              let q129 := Oom.V (shield 1000000000000000000 * c.R)
                              have q131 := fun (q128 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q129 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q129 _ _ _ rfl) q128)
                              let q133 := Oom.V (shield 1000000000000000000 * c.R0)
                              have q135 := fun (q132 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q133 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q133 _ _ _ rfl) q132)
                              have q136 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                              let q139 := Oom.V (shield 1000000000000000000 * c.M)
                              have q141 := fun (q138 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q139 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q139 _ _ _ rfl) q138)
                              have q142 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                              have q146 := fun (q144 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q144)
                              have q147 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                              have q148 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q147)
                              have q149 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q150 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                              have q151 := Oom.fuse_pos _ _ _ _ _ _ q150 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q148
                              have q152 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q153 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                              have q155 := Oom.fuse_neg _ _ _ _ _ _ q154 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q151
                              have q156 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q146 q155)
                              have q157 := Oom.fuse_pos _ _ _ _ _ _ q143 rfl rfl rfl true _ Oom.miss_zero q156
                              have q158 := Oom.fuse_left _ _ _ _ _ _ q119 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                              have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 q139 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q160 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                              have q161 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q160
                              have q162 := Oom.fuse_neg _ _ _ _ _ _ q161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q157
                              have q163 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q139 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q162
                              have q164 := Oom.fuse_cancel _ _ _ _ _ _ q13 q139 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                              have q166 := Oom.fuse_pos _ _ _ _ _ _ q165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q163)
                              have q167 := Oom.fuse_left _ _ _ _ _ _ q4 q139 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q160
                              have q170 := Oom.fuse_neg _ _ _ _ _ _ q169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q166
                              have q171 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q141 q170)
                              have q172 := Oom.fuse_pos _ _ _ _ _ _ q137 rfl rfl rfl true _ Oom.miss_zero q171
                              have q173 := Oom.fuse_left _ _ _ _ _ _ q119 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                              have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 q133 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q175 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                              have q176 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q175
                              have q177 := Oom.fuse_neg _ _ _ _ _ _ q176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q172
                              have q178 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q133 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q177
                              have q179 := Oom.fuse_cancel _ _ _ _ _ _ q13 q133 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q180 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                              have q181 := Oom.fuse_pos _ _ _ _ _ _ q180 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q178)
                              have q182 := Oom.fuse_left _ _ _ _ _ _ q4 q133 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q183 := Oom.fuse_cancel _ _ _ _ _ _ q182 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q184 := Oom.fuse_both _ _ _ _ _ _ q183 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q175
                              have q185 := Oom.fuse_neg _ _ _ _ _ _ q184 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q181
                              have q186 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q135 q185)
                              have q187 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                              have q189 := Oom.fuse_pos _ _ _ _ _ _ q188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q186
                              have q190 := Oom.fuse_left _ _ _ _ _ _ q119 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                              have q191 := Oom.fuse_cancel _ _ _ _ _ _ q190 q129 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q192 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                              have q193 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q192
                              have q194 := Oom.fuse_neg _ _ _ _ _ _ q193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q189
                              have q195 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q129 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q194
                              have q196 := Oom.fuse_cancel _ _ _ _ _ _ q13 q129 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q197 := Oom.fuse_both _ _ _ _ _ _ q196 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                              have q198 := Oom.fuse_pos _ _ _ _ _ _ q197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q195)
                              have q199 := Oom.fuse_left _ _ _ _ _ _ q4 q129 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q200 := Oom.fuse_cancel _ _ _ _ _ _ q199 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q201 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q192
                              have q202 := Oom.fuse_neg _ _ _ _ _ _ q201 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q198
                              have q203 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q131 q202)
                              have q204 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                              have q206 := Oom.fuse_pos _ _ _ _ _ _ q205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q203
                              have q207 := Oom.fuse_left _ _ _ _ _ _ q119 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                              have q208 := Oom.fuse_cancel _ _ _ _ _ _ q207 q125 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q209 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                              have q210 := Oom.fuse_both _ _ _ _ _ _ q208 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q209
                              have q211 := Oom.fuse_neg _ _ _ _ _ _ q210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q206
                              have q212 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q125 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q211
                              have q213 := Oom.fuse_cancel _ _ _ _ _ _ q13 q125 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q214 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                              have q215 := Oom.fuse_pos _ _ _ _ _ _ q214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q212)
                              have q216 := Oom.fuse_left _ _ _ _ _ _ q4 q125 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q217 := Oom.fuse_cancel _ _ _ _ _ _ q216 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q209
                              have q219 := Oom.fuse_neg _ _ _ _ _ _ q218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q215
                              have q220 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q127 q219)
                              have q221 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q222 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                              have q223 := Oom.fuse_pos _ _ _ _ _ _ q222 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q220
                              have q224 := Oom.fuse_neg _ _ _ _ _ _ q123 rfl rfl rfl false false q223
                              have q225 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q116 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q224
                              have q226 := Oom.fuse_cancel _ _ _ _ _ _ q13 q116 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                              have q228 := Oom.fuse_pos _ _ _ _ _ _ q227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q225)
                              have q229 := Oom.fuse_left _ _ _ _ _ _ q4 q116 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q122
                              have q232 := Oom.fuse_neg _ _ _ _ _ _ q231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q228
                              have q233 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q118 q232)
                              have q234 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                              have q235 := Oom.fuse_cancel _ _ _ _ _ _ q234 q5 (Int.negSucc 1999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q236 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                              have q237 := Oom.fuse_both _ _ _ _ _ _ q235 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                (Int.negSucc 0) q236
                              have q238 := Oom.fuse_pos _ _ _ _ _ _ q237 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q233
                              have q239 := Oom.fuse_left _ _ _ _ _ _ q13 q5 (Int.negSucc 1999) (Int.negSucc 1999) rfl
                              have q240 := Oom.fuse_cancel _ _ _ _ _ _ q239 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q241 := Oom.fuse_both _ _ _ _ _ _ q240 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q242 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 0) Oom.dotZ)) (Oom.Laws.L_zeroRow _ rfl)
                              have q243 := Oom.fuse_pos _ _ _ _ _ _ q241 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q238 q242
                              have q244 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 q70 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q247 := Oom.fuse_neg _ _ _ _ _ _ q246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q243
                              have q248 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q70 (Oom.dot (Int.ofNat 1) (Oom.L (L c)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                                (Oom.dot (Int.negSucc 0) q70 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ q74 q114 q247
                              have q249 := Oom.fuse_cancel _ _ _ _ _ _ q78 q70 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q250 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q251 := Oom.fuse_pos _ _ _ _ _ _ q250 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q248)
                              have q252 := Oom.fuse_neg _ _ _ _ _ _ q73 rfl rfl rfl false false q251
                              have q253 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q18 (Oom.dot (Int.ofNat 1) q70 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q68)) q252
                              have q254 := Oom.fuse_pos _ _ _ _ _ _ q30 rfl rfl rfl true _ q65 (Oom.FM.Forward.toHolds _ _ q253)
                              have q255 := Oom.fuse_neg _ _ _ _ _ _ q26 rfl rfl rfl false false q254
                              have q256 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2001) (Int.ofNat 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                              have q257 := Oom.fuse_cancel _ _ _ _ _ _ q256 q5 (Int.negSucc 2000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q258 := @Eq.refl ℤ (Int.negSucc 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                              have q259 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                (Int.negSucc 0) q258
                              have q260 := Oom.fuse_pos _ _ _ _ _ _ q259 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q233
                              have q261 := Oom.fuse_cancel _ _ _ _ _ _ q6 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                              have q263 := Oom.fuse_neg _ _ _ _ _ _ q262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q260
                              have q264 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q22 q255 q263)
                              have q265 := Oom.fuse_pos _ _ _ _ _ _ q16 rfl rfl rfl true _ Oom.miss_zero q264
                              have q266 := Oom.fuse_neg _ _ _ _ _ _ q12 rfl rfl rfl false false q265
                              have q267 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 47)
                              have q268 := Oom.fuse_both _ _ _ _ _ _ q267 q5 (Int.ofNat 2001) (Int.negSucc 2047) (Int.negSucc 0) rfl
                              have q269 := Oom.fuse_cancel _ _ _ _ _ _ q268 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q271 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                              have q272 := Oom.fuse_cancel _ _ _ _ _ _ q271 q5 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                              have q273 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                              have q274 := Oom.fuse_both _ _ _ _ _ _ q272 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q273
                              have q275 := Oom.fuse_pos _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q233
                              let q277 := Oom.L q2
                              have q280 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.negSucc 2047) (Int.ofNat 2048) rfl
                              have q281 := Oom.fuse_left _ _ _ _ _ _ q280 q277 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q282 := Oom.fuse_cancel _ _ _ _ _ _ q281 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q284 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (shield_eq 2048) (@Eq.refl Bool true)
                              have q285 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2048)
                              have q286 := Oom.fuse_right _ _ _ _ _ _ q285 q5 (Int.negSucc 2047) (Int.ofNat 1) rfl
                              have q287 := Oom.fuse_left _ _ _ _ _ _ q286 q45 (Int.negSucc 2047) (Int.negSucc 0) rfl
                              have q288 := Oom.fuse_cancel _ _ _ _ _ _ q287 q277 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q292 := fun (q290 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q45 (Oom.dot (Int.negSucc 0) q38 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q38 q45 _ _ rfl) q290)
                              have q293 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q294 := Oom.fuse_left _ _ _ _ _ _ q293 q38 (Int.negSucc 0) (Int.negSucc 0) rfl
                              have q295 := Oom.fuse_cancel _ _ _ _ _ _ q294 q45 (Int.ofNat 1) (Int.ofNat 1) rfl
                              have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                              have q297 := Oom.fuse_cancel _ _ _ _ _ _ q13 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                              have q298 := Oom.fuse_cancel _ _ _ _ _ _ q297 q38 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q300 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                              have q301 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q38 (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))) q300
                              have q302 := Oom.fuse_pos _ _ _ _ _ _ q299 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q301
                              have q303 := Oom.fuse_neg _ _ _ _ _ _ q296 rfl rfl rfl false false q302
                              have q304 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q292 q303)
                              have q305 := Oom.fuse_cancel _ _ _ _ _ _ q297 q45 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q306 := Oom.fuse_both _ _ _ _ _ _ q305 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q307 := Oom.fuse_pos _ _ _ _ _ _ q306 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q304
                              have q308 := Oom.fuse_neg _ _ _ _ _ _ q289 rfl rfl rfl false false q307
                              have q309 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q277 (Oom.dot (Int.negSucc 2047) q45 Oom.dotZ)))) _ q284 q308
                              have q310 := Oom.fuse_cancel _ _ _ _ _ _ q13 q5 (Int.ofNat 2048) (Int.negSucc 2047) rfl
                              have q311 := Oom.fuse_cancel _ _ _ _ _ _ q310 q277 (Int.negSucc 0) (Int.ofNat 1) rfl
                              have q312 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                              have q313 := Oom.fuse_pos _ _ _ _ _ _ q312 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q309)
                              have q314 := Oom.fuse_neg _ _ _ _ _ _ q283 rfl rfl rfl true true q313
                              have q318 := fun (q1 : Nat.lt q2 q3) => have q279 := (fun (q276 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) q277 Oom.dotZ)))) => And.left
                                (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q277 q10 _ _ rfl) q276) :); have q315 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q279 q314) :);
                                have q316 := (Oom.fuse_pos _ _ _ _ _ _ q270 rfl rfl rfl false _ q275 q315 :);
                                (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 1) q8 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q3 _ (@Oom.sum_bound _ _ _)) q266 q316 :)
                              exact Nat.le_of_not_gt q318)

set_option maxHeartbeats 4000000 in
/-- Each present exterior chunk costs q over its low lanes. -/
lemma ext_time_sum : (∑ i, w.extTime i) = #w.wired * c.q := by
  have h : Fintype.card (Vec (lo c)) * L c = c.q := by (set_option backward.isDefEq.respectTransparency false in
                                                        have q2 := @Nat.instNeZeroSucc 1
                                                        let q3 := Fintype.card (Vec (lo c)) * L c
                                                        let q5 := Oom.L q3
                                                        let q6 := Oom.L (L c)
                                                        let q7 := Oom.L (Fintype.card (Vec (lo c)))
                                                        let q9 := Oom.dot (Int.negSucc 0) q5 Oom.dotZ
                                                        have q11 := fun (q4 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.ofNat 1) q7 Oom.dotZ))))) (q8 : Oom.Miss false
                                                          (Oom.dot (Int.negSucc 0) Oom.dotU q9)) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q3)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q5 _ _ _
                                                          (@Oom.Order.step _ _ q7 q6 _ _ rfl) rfl) q4) q8
                                                        have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                        let q13 := Oom.V c.dp
                                                        have q14 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.negSucc 19) (Int.ofNat 20) rfl
                                                        let q15 := Oom.V c.dJ
                                                        have q16 := Oom.fuse_right _ _ _ _ _ _ q14 q15 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                        have q17 := Oom.fuse_left _ _ _ _ _ _ q16 q7 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q18 := Oom.fuse_left _ _ _ _ _ _ q17 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q21 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                        have q22 := Oom.fuse_both _ _ _ _ _ _ q21 q13 (Int.ofNat 20) (Int.ofNat 2000) (Int.ofNat 2020) rfl
                                                        have q23 := Oom.fuse_left _ _ _ _ _ _ q22 q15 (Int.negSucc 9) (Int.negSucc 9) rfl
                                                        have q24 := Oom.fuse_left _ _ _ _ _ _ q23 q7 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q27 := Oom.fuse_cancel _ _ _ _ _ _ q21 q13 (Int.ofNat 2020) (Int.negSucc 2019) rfl
                                                        have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q15 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                        have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q31 := Oom.eq_le _ _ (@Oom.fcard (Vec (lo c)) Pi.instFintype)
                                                        have q32 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.negSucc 2019) (Int.ofNat 2020) rfl
                                                        have q33 := Oom.fuse_right _ _ _ _ _ _ q32 q15 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                        let q34 := Oom.L (Nat.card (Vec (lo c)))
                                                        have q35 := Oom.fuse_left _ _ _ _ _ _ q33 q34 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 q7 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q38 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector (lo c)))
                                                        have q39 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ lo c :))
                                                        let q40 := Oom.V (block c)
                                                        have q41 := Oom.fuse_left _ _ _ _ _ _ q32 q40 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q42 := Oom.fuse_right _ _ _ _ _ _ q41 q15 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                        let q43 := Oom.V (c.dH - hi c)
                                                        have q44 := Oom.fuse_left _ _ _ _ _ _ q42 q43 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                        let q45 := Oom.V (c.dH - hi c - block c)
                                                        have q46 := Oom.fuse_cancel _ _ _ _ _ _ q44 q45 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q48 := Oom.fuse_both _ _ _ _ _ _ q21 q13 (Int.ofNat 2020) (Int.negSucc 19) (Int.ofNat 2000) rfl
                                                        have q49 := Oom.fuse_left _ _ _ _ _ _ q48 q40 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q15 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                        have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 q43 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        let q54 := Oom.V (shield 2000 * c.dp)
                                                        have q55 := Oom.eq_le _ (block c) (@Eq.refl ℕ (shield 2000 * c.dp))
                                                        have q57 := fun (q53 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q40 (Oom.dot (Int.negSucc 0) q54 Oom.dotZ)))) => Oom.Laws.V_le _ _ q55
                                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q54 q40 _ _ rfl) q53)
                                                        have q58 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.negSucc 1999) (Int.ofNat 2000) rfl
                                                        have q59 := Oom.fuse_left _ _ _ _ _ _ q58 q54 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 q40 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q62 := Oom.fuse_cancel _ _ _ _ _ _ q21 q13 (Int.ofNat 2000) (Int.negSucc 1999) rfl
                                                        have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 q54 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q65 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 2000 * c.dp)) _ (shield_eq 2000)
                                                        have q66 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q54 (Oom.dot (Int.negSucc 1999) q13 Oom.dotZ))) q65
                                                        have q67 := Oom.fuse_pos _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q66
                                                        have q68 := Oom.fuse_neg _ _ _ _ _ _ q61 rfl rfl rfl false false q67
                                                        have q69 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q57 q68)
                                                        have q70 := Oom.fuse_cancel _ _ _ _ _ _ q62 q40 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q72 := Oom.fuse_pos _ _ _ _ _ _ q71 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q69
                                                        let q74 := Oom.V (hi c)
                                                        let q75 := Oom.V c.dH
                                                        have q78 := fun (q73 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 (Oom.dot (Int.negSucc 0) q74 (Oom.dot (Int.ofNat 1) q75 Oom.dotZ)))))
                                                          (q76 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 Oom.dotZ))) => Oom.Laws.V_sub_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q43 _ _ _
                                                          (@Oom.Order.step _ _ q75 q74 _ _ rfl) rfl) q73) q76
                                                        have q79 := Oom.fuse_left _ _ _ _ _ _ q16 q75 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q80 := Oom.fuse_left _ _ _ _ _ _ q79 q74 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 q43 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q83 := Oom.fuse_cancel _ _ _ _ _ _ q21 q13 (Int.ofNat 20) (Int.negSucc 19) rfl
                                                        have q84 := Oom.fuse_left _ _ _ _ _ _ q83 q15 (Int.negSucc 9) (Int.negSucc 9) rfl
                                                        have q85 := Oom.fuse_left _ _ _ _ _ _ q84 q75 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 q74 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q88 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
                                                        have q89 := Oom.fuse_right _ _ _ _ _ _ q12 q15 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                        let q90 := Oom.V (10 * c.dJ)
                                                        have q91 := Oom.fuse_left _ _ _ _ _ _ q89 q90 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 q75 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q94 := Oom.fuse_cancel _ _ _ _ _ _ q21 q15 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                        have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 q90 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q97 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                        have q98 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q90 (Oom.dot (Int.ofNat 10) q15 Oom.dotZ))) q97
                                                        have q99 := Oom.fuse_pos _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q98
                                                        have q100 := Oom.fuse_neg _ _ _ _ _ _ q93 rfl rfl rfl false false q99
                                                        have q101 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q75 (Oom.dot (Int.ofNat 1) q90 Oom.dotZ)))) _ q88 q100
                                                        have q102 := Oom.fuse_cancel _ _ _ _ _ _ q94 q75 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q103 := Oom.fuse_both _ _ _ _ _ _ q102 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q104 := Oom.fuse_pos _ _ _ _ _ _ q103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q101)
                                                        let q106 := Oom.V (20 * c.dp)
                                                        have q108 := fun (q105 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q74 (Oom.dot (Int.negSucc 0) q106 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ (hi c)
                                                          (@Eq.refl ℕ (20 * c.dp))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q106 q74 _ _ rfl) q105)
                                                        have q109 := Oom.fuse_left _ _ _ _ _ _ q14 q106 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q110 := Oom.fuse_cancel _ _ _ _ _ _ q109 q74 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q112 := Oom.fuse_cancel _ _ _ _ _ _ q83 q106 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q113 := Oom.fuse_both _ _ _ _ _ _ q112 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q114 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (20 * c.dp)) _ (@Eq.refl ℕ 20)
                                                        have q115 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q106 (Oom.dot (Int.negSucc 19) q13 Oom.dotZ))) q114
                                                        have q116 := Oom.fuse_pos _ _ _ _ _ _ q113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q115
                                                        have q117 := Oom.fuse_neg _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q116
                                                        have q118 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q108 q117)
                                                        have q119 := Oom.fuse_pos _ _ _ _ _ _ q87 rfl rfl rfl true _ q104 q118
                                                        have q120 := Oom.fuse_neg _ _ _ _ _ _ q82 rfl rfl rfl false false q119
                                                        have q121 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10)
                                                        have q122 := Oom.fuse_right _ _ _ _ _ _ q121 q13 (Int.negSucc 19) (Int.ofNat 2) rfl
                                                        have q123 := Oom.fuse_right _ _ _ _ _ _ q122 q15 (Int.ofNat 10) (Int.negSucc 0) rfl
                                                        have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 q43 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q126 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999998)
                                                        have q127 := Oom.fuse_both _ _ _ _ _ _ q126 q13 (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                        have q128 := Oom.fuse_cancel _ _ _ _ _ _ q127 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        let q131 := Oom.V (shield 1000000000000000000 * c.S)
                                                        have q133 := fun (q130 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q13 (Oom.dot (Int.negSucc 0) q131 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q131 q13 _ _ rfl) q130)
                                                        have q134 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                        have q135 := Oom.fuse_left _ _ _ _ _ _ q134 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                        have q136 := Oom.fuse_cancel _ _ _ _ _ _ q135 q131 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q137 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        have q138 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 0)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q137
                                                        let q140 := Oom.V (shield 1000000000000000000 * c.dS)
                                                        have q142 := fun (q139 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q140 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                          (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q140 _ _ _ rfl) q139)
                                                        let q144 := Oom.V (shield 1000000000000000000 * c.R)
                                                        have q146 := fun (q143 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q144 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                          (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q144 _ _ _ rfl) q143)
                                                        let q148 := Oom.V (shield 1000000000000000000 * c.R0)
                                                        have q150 := fun (q147 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q148 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                          (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q148 _ _ _ rfl) q147)
                                                        have q151 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                        let q154 := Oom.V (shield 1000000000000000000 * c.M)
                                                        have q156 := fun (q153 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q154 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                          (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q154 _ _ _ rfl) q153)
                                                        have q157 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q158 := Oom.fuse_both _ _ _ _ _ _ q157 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                        have q161 := fun (q159 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                          Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q159)
                                                        have q162 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                        have q163 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q162)
                                                        have q164 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                        have q166 := Oom.fuse_pos _ _ _ _ _ _ q165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q163
                                                        have q167 := Oom.fuse_left _ _ _ _ _ _ q12 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                        have q170 := Oom.fuse_neg _ _ _ _ _ _ q169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q166
                                                        have q171 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q161 q170)
                                                        have q172 := Oom.fuse_pos _ _ _ _ _ _ q158 rfl rfl rfl true _ Oom.miss_zero q171
                                                        have q173 := Oom.fuse_left _ _ _ _ _ _ q134 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                        have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 q154 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q175 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                        have q176 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q175
                                                        have q177 := Oom.fuse_neg _ _ _ _ _ _ q176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q172
                                                        have q178 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q154 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q177
                                                        have q179 := Oom.fuse_cancel _ _ _ _ _ _ q21 q154 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q180 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                        have q181 := Oom.fuse_pos _ _ _ _ _ _ q180 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q178)
                                                        have q182 := Oom.fuse_left _ _ _ _ _ _ q12 q154 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q183 := Oom.fuse_cancel _ _ _ _ _ _ q182 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q184 := Oom.fuse_both _ _ _ _ _ _ q183 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q175
                                                        have q185 := Oom.fuse_neg _ _ _ _ _ _ q184 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q181
                                                        have q186 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q156 q185)
                                                        have q187 := Oom.fuse_pos _ _ _ _ _ _ q152 rfl rfl rfl true _ Oom.miss_zero q186
                                                        have q188 := Oom.fuse_left _ _ _ _ _ _ q134 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                        have q189 := Oom.fuse_cancel _ _ _ _ _ _ q188 q148 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q190 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                        have q191 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                          (Int.ofNat 1000000000000000000000000000000000000) q190
                                                        have q192 := Oom.fuse_neg _ _ _ _ _ _ q191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q187
                                                        have q193 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q148 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q192
                                                        have q194 := Oom.fuse_cancel _ _ _ _ _ _ q21 q148 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                        have q196 := Oom.fuse_pos _ _ _ _ _ _ q195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q193)
                                                        have q197 := Oom.fuse_left _ _ _ _ _ _ q12 q148 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q190
                                                        have q200 := Oom.fuse_neg _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q196
                                                        have q201 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q150 q200)
                                                        have q202 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                        have q204 := Oom.fuse_pos _ _ _ _ _ _ q203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q201
                                                        have q205 := Oom.fuse_left _ _ _ _ _ _ q134 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                        have q206 := Oom.fuse_cancel _ _ _ _ _ _ q205 q144 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q207 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        have q208 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q207
                                                        have q209 := Oom.fuse_neg _ _ _ _ _ _ q208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q204
                                                        have q210 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q144 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q209
                                                        have q211 := Oom.fuse_cancel _ _ _ _ _ _ q21 q144 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                        have q213 := Oom.fuse_pos _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q210)
                                                        have q214 := Oom.fuse_left _ _ _ _ _ _ q12 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q215 := Oom.fuse_cancel _ _ _ _ _ _ q214 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q207
                                                        have q217 := Oom.fuse_neg _ _ _ _ _ _ q216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q213
                                                        have q218 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q146 q217)
                                                        have q219 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                        have q221 := Oom.fuse_pos _ _ _ _ _ _ q220 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q218
                                                        have q222 := Oom.fuse_left _ _ _ _ _ _ q134 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                        have q223 := Oom.fuse_cancel _ _ _ _ _ _ q222 q140 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q224 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        have q225 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q224
                                                        have q226 := Oom.fuse_neg _ _ _ _ _ _ q225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q221
                                                        have q227 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q140 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q226
                                                        have q228 := Oom.fuse_cancel _ _ _ _ _ _ q21 q140 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                        have q230 := Oom.fuse_pos _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q227)
                                                        have q231 := Oom.fuse_left _ _ _ _ _ _ q12 q140 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q232 := Oom.fuse_cancel _ _ _ _ _ _ q231 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q224
                                                        have q234 := Oom.fuse_neg _ _ _ _ _ _ q233 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q230
                                                        have q235 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q142 q234)
                                                        have q236 := Oom.fuse_cancel _ _ _ _ _ _ q21 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                        have q238 := Oom.fuse_pos _ _ _ _ _ _ q237 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q235
                                                        have q239 := Oom.fuse_neg _ _ _ _ _ _ q138 rfl rfl rfl false false q238
                                                        have q240 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q131 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q239
                                                        have q241 := Oom.fuse_cancel _ _ _ _ _ _ q21 q131 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                        have q243 := Oom.fuse_pos _ _ _ _ _ _ q242 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q240)
                                                        have q244 := Oom.fuse_left _ _ _ _ _ _ q12 q131 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 0)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q137
                                                        have q247 := Oom.fuse_neg _ _ _ _ _ _ q246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q243
                                                        have q248 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q133 q247)
                                                        have q249 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        have q250 := Oom.fuse_cancel _ _ _ _ _ _ q249 q13 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q251 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        have q252 := Oom.fuse_both _ _ _ _ _ _ q250 Oom.dotU (Int.ofNat 0)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q251
                                                        have q253 := Oom.fuse_pos _ _ _ _ _ _ q252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q248
                                                        let q255 := Oom.V (shield 1000000000000000000 * c.dp)
                                                        have q257 := fun (q254 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q15 (Oom.dot (Int.negSucc 0) q255 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
                                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q255 q15 _ _ rfl) q254)
                                                        have q258 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                        have q259 := Oom.fuse_left _ _ _ _ _ _ q258 q255 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q260 := Oom.fuse_cancel _ _ _ _ _ _ q259 q15 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q261 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q262 := Oom.fuse_cancel _ _ _ _ _ _ q21 q13 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                        have q263 := Oom.fuse_cancel _ _ _ _ _ _ q262 q255 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q264 := Oom.fuse_both _ _ _ _ _ _ q263 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q265 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q255 (Oom.dot (Int.negSucc 999999999999999999) q13 Oom.dotZ)))
                                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                        have q266 := Oom.fuse_pos _ _ _ _ _ _ q264 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q265
                                                        have q267 := Oom.fuse_neg _ _ _ _ _ _ q261 rfl rfl rfl false false q266
                                                        have q268 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q257 q267)
                                                        have q269 := Oom.fuse_pos _ _ _ _ _ _ q129 rfl rfl rfl true _ q253 q268
                                                        have q270 := Oom.fuse_neg _ _ _ _ _ _ q125 rfl rfl rfl false false q269
                                                        have q271 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q78 q120 q270)
                                                        have q272 := Oom.fuse_pos _ _ _ _ _ _ q52 rfl rfl rfl true _ q72 q271
                                                        have q273 := Oom.fuse_neg _ _ _ _ _ _ q47 rfl rfl rfl false false q272
                                                        have q274 := Oom.fuse_right _ _ _ _ _ _ q121 q13 (Int.negSucc 2019) (Int.ofNat 202) rfl
                                                        have q275 := Oom.fuse_right _ _ _ _ _ _ q274 q15 (Int.ofNat 10) (Int.negSucc 0) rfl
                                                        have q276 := Oom.fuse_cancel _ _ _ _ _ _ q275 q45 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q277 := Oom.fuse_both _ _ _ _ _ _ q276 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q278 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999798)
                                                        have q279 := Oom.fuse_both _ _ _ _ _ _ q278 q13 (Int.ofNat 202) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                        have q280 := Oom.fuse_cancel _ _ _ _ _ _ q279 q15 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q281 := Oom.fuse_both _ _ _ _ _ _ q280 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q282 := Oom.fuse_pos _ _ _ _ _ _ q281 rfl rfl rfl true _ q253 q268
                                                        have q283 := Oom.fuse_neg _ _ _ _ _ _ q277 rfl rfl rfl false false q282
                                                        let q284 := Oom.dot (Int.negSucc 0) q45 Oom.dotZ
                                                        have q285 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q45 (Oom.dot (Int.ofNat 1) q43 (Oom.dot (Int.negSucc 0) q40 Oom.dotZ)))))
                                                          (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q284)) _ (@Oom.Laws.V_sub_up _ _ _ rfl) q273 q283
                                                        have q286 := Oom.fuse_cancel _ _ _ _ _ _ q28 q45 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q288 := Oom.fuse_pos _ _ _ _ _ _ q287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q285)
                                                        have q289 := Oom.fuse_left _ _ _ _ _ _ q33 q45 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        let q290 := Oom.V (lo c)
                                                        have q291 := Oom.fuse_cancel _ _ _ _ _ _ q289 q290 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q293 := Oom.fuse_neg _ _ _ _ _ _ q292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q288
                                                        have q294 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q290 (Oom.dot (Int.ofNat 1) q45 Oom.dotZ)))) _ (@Oom.Laws.V_le _ _
                                                          (@Oom.eq_le _ _ rfl)) q293
                                                        have q295 := Oom.fuse_cancel _ _ _ _ _ _ q28 q290 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q297 := Oom.fuse_pos _ _ _ _ _ _ q296 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q294)
                                                        have q298 := Oom.fuse_left _ _ _ _ _ _ q33 q290 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        let q299 := Oom.L (2 ^ lo c)
                                                        have q300 := Oom.fuse_cancel _ _ _ _ _ _ q298 q299 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q301 := Oom.fuse_both _ _ _ _ _ _ q300 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q302 := Oom.fuse_neg _ _ _ _ _ _ q301 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q297
                                                        have q303 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q299 (Oom.dot (Int.ofNat 1) q290 Oom.dotZ)))) _ q39 q302
                                                        have q304 := Oom.fuse_cancel _ _ _ _ _ _ q28 q299 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q306 := Oom.fuse_pos _ _ _ _ _ _ q305 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q303)
                                                        have q307 := Oom.fuse_left _ _ _ _ _ _ q33 q299 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q308 := Oom.fuse_cancel _ _ _ _ _ _ q307 q34 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q309 := Oom.fuse_both _ _ _ _ _ _ q308 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q310 := Oom.fuse_neg _ _ _ _ _ _ q309 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q306
                                                        have q311 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q34 (Oom.dot (Int.ofNat 1) q299 Oom.dotZ)))) _ q38 q310
                                                        have q312 := Oom.fuse_cancel _ _ _ _ _ _ q28 q34 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q314 := Oom.fuse_pos _ _ _ _ _ _ q313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q311)
                                                        have q315 := Oom.fuse_neg _ _ _ _ _ _ q37 rfl rfl rfl false false q314
                                                        have q316 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q7 (Oom.dot (Int.ofNat 1) q34 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q31) q315
                                                        have q317 := Oom.fuse_pos _ _ _ _ _ _ q30 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q316)
                                                        have q318 := Oom.Laws.L_leRow _ _ (Oom.eq_le (L c) _ (@Eq.refl ℕ (2 ^ block c :)))
                                                        have q319 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.ofNat 2000) (Int.negSucc 1999) rfl
                                                        let q320 := Oom.L (2 ^ block c)
                                                        have q321 := Oom.fuse_left _ _ _ _ _ _ q319 q320 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q322 := Oom.fuse_cancel _ _ _ _ _ _ q321 q6 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q323 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q324 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ block c :))
                                                        have q325 := Oom.eq_le (block c) _ (@Eq.refl ℕ (shield 2000 * c.dp))
                                                        have q326 := Oom.fuse_cancel _ _ _ _ _ _ q21 q13 (Int.negSucc 1999) (Int.ofNat 2000) rfl
                                                        have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 q54 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q329 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (shield 2000 * c.dp)) _ (shield_eq 2000)
                                                        have q330 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q54 (Oom.dot (Int.ofNat 2000) q13 Oom.dotZ))) q329
                                                        have q331 := Oom.fuse_pos _ _ _ _ _ _ q328 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q330
                                                        have q332 := Oom.fuse_left _ _ _ _ _ _ q319 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q333 := Oom.fuse_cancel _ _ _ _ _ _ q332 q40 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q334 := Oom.fuse_both _ _ _ _ _ _ q333 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q335 := Oom.fuse_neg _ _ _ _ _ _ q334 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q331
                                                        have q336 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q40 (Oom.dot (Int.ofNat 1) q54 Oom.dotZ)))) _ (Oom.Laws.V_le _ _ q325) q335
                                                        have q337 := Oom.fuse_cancel _ _ _ _ _ _ q326 q40 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q339 := Oom.fuse_pos _ _ _ _ _ _ q338 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q336)
                                                        have q340 := Oom.fuse_left _ _ _ _ _ _ q319 q40 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q341 := Oom.fuse_cancel _ _ _ _ _ _ q340 q320 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q342 := Oom.fuse_both _ _ _ _ _ _ q341 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q343 := Oom.fuse_neg _ _ _ _ _ _ q342 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q339
                                                        have q344 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q320 (Oom.dot (Int.ofNat 1) q40 Oom.dotZ)))) _ q324 q343
                                                        have q345 := Oom.fuse_cancel _ _ _ _ _ _ q326 q320 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q346 := Oom.fuse_both _ _ _ _ _ _ q345 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q347 := Oom.fuse_pos _ _ _ _ _ _ q346 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q344)
                                                        have q348 := Oom.fuse_neg _ _ _ _ _ _ q323 rfl rfl rfl false false q347
                                                        have q349 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 (Oom.dot (Int.ofNat 1) q320 Oom.dotZ)))) _ q318 q348
                                                        have q350 := Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl true _ q317 (Oom.FM.Forward.toHolds _ _ q349)
                                                        have q351 := Oom.fuse_neg _ _ _ _ _ _ q20 rfl rfl rfl false false q350
                                                        have q352 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
                                                        have q353 := Oom.fuse_both _ _ _ _ _ _ q352 q13 (Int.ofNat 20) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999979) rfl
                                                        have q354 := Oom.fuse_cancel _ _ _ _ _ _ q353 q15 (Int.negSucc 9) (Int.ofNat 1) rfl
                                                        have q355 := Oom.fuse_both _ _ _ _ _ _ q354 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have q356 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980)
                                                          (Int.ofNat 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                        have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 q13 (Int.negSucc 9999999999999999979) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q358 := @Eq.refl ℤ (Int.negSucc 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        have q359 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.negSucc 0)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q358
                                                        have q360 := Oom.fuse_pos _ _ _ _ _ _ q359 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q248
                                                        have q361 := Oom.fuse_pos _ _ _ _ _ _ q355 rfl rfl rfl true _ q360 q268
                                                        have q362 := Oom.fuse_cancel _ _ _ _ _ _ q16 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q363 := Oom.fuse_both _ _ _ _ _ _ q362 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have q364 := Oom.fuse_neg _ _ _ _ _ _ q363 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q361
                                                        have q365 := Oom.fuse_cancel _ _ _ _ _ _ q21 q13 (Int.negSucc 19) (Int.ofNat 20) rfl
                                                        have q366 := Oom.fuse_cancel _ _ _ _ _ _ q365 q15 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                        have q367 := Oom.fuse_cancel _ _ _ _ _ _ q366 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q368 := Oom.fuse_both _ _ _ _ _ _ q367 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        let q370 := Oom.L c.q
                                                        have q373 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.ofNat 20) (Int.negSucc 19) rfl
                                                        have q374 := Oom.fuse_right _ _ _ _ _ _ q373 q15 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                        have q375 := Oom.fuse_left _ _ _ _ _ _ q374 q370 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q376 := Oom.fuse_cancel _ _ _ _ _ _ q375 q5 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q377 := Oom.fuse_both _ _ _ _ _ _ q376 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        let q379 := c.p ^ 20
                                                        let q380 := Oom.L (c.H / q379)
                                                        let q381 := Oom.dot (Int.negSucc 0) q380 Oom.dotZ
                                                        have q383 := fun (q378 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q370 q381))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.q_eq c)))
                                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q380 q370 _ q381 rfl) q378)
                                                        have q384 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                                        have q385 := Oom.binary_eq _ _ (Scale.H_eq c) (Binary.pow c.dH q384)
                                                        have q386 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q384)
                                                        have q387 := Oom.Laws.L_div_exact _ _ _ rfl q385 (Binary.pow 20 q386)
                                                        let q388 := Oom.L q379
                                                        have q389 := Oom.fuse_left _ _ _ _ _ _ q373 q388 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q390 := Oom.fuse_right _ _ _ _ _ _ q389 q15 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                        let q391 := Oom.L c.H
                                                        have q392 := Oom.fuse_left _ _ _ _ _ _ q390 q391 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have q393 := Oom.fuse_cancel _ _ _ _ _ _ q392 q380 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q394 := Oom.fuse_both _ _ _ _ _ _ q393 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q395 := Oom.fuse_left _ _ _ _ _ _ q21 q13 (Int.negSucc 19) (Int.negSucc 19) rfl
                                                        have q396 := Oom.fuse_left _ _ _ _ _ _ q395 q388 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q397 := Oom.fuse_cancel _ _ _ _ _ _ q396 q15 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                        have q398 := Oom.fuse_cancel _ _ _ _ _ _ q397 q391 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q399 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q400 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q379) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                                        have q401 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20)
                                                        have q402 := Oom.fuse_right _ _ _ _ _ _ q401 q13 (Int.ofNat 20) (Int.negSucc 0) rfl
                                                        let q403 := Oom.L c.p
                                                        have q404 := Oom.fuse_left _ _ _ _ _ _ q402 q403 (Int.ofNat 20) (Int.ofNat 1) rfl
                                                        have q405 := Oom.fuse_cancel _ _ _ _ _ _ q404 q388 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q406 := Oom.fuse_both _ _ _ _ _ _ q405 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q407 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                                        have q408 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        let q409 := Oom.L (2 ^ c.dp)
                                                        have q410 := Oom.fuse_left _ _ _ _ _ _ q408 q409 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q411 := Oom.fuse_cancel _ _ _ _ _ _ q410 q403 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q412 := Oom.fuse_both _ _ _ _ _ _ q411 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q413 := Oom.fuse_cancel _ _ _ _ _ _ q21 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q414 := Oom.fuse_cancel _ _ _ _ _ _ q413 q409 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q415 := Oom.fuse_both _ _ _ _ _ _ q414 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q416 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                                        have q417 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q409 (Oom.dot (Int.ofNat 1) q13 Oom.dotZ))) q416
                                                        have q418 := Oom.fuse_pos _ _ _ _ _ _ q415 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q417
                                                        have q419 := Oom.fuse_neg _ _ _ _ _ _ q412 rfl rfl rfl false false q418
                                                        have q420 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q403 (Oom.dot (Int.ofNat 1) q409 Oom.dotZ)))) _ q407 q419
                                                        have q421 := Oom.fuse_cancel _ _ _ _ _ _ q413 q403 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q422 := Oom.fuse_both _ _ _ _ _ _ q421 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q423 := Oom.fuse_pos _ _ _ _ _ _ q422 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q420)
                                                        have q424 := Oom.fuse_neg _ _ _ _ _ _ q406 rfl rfl rfl false false q423
                                                        have q425 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                        have q426 := Oom.fuse_cancel _ _ _ _ _ _ q425 q13 (Int.negSucc 19) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q427 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        have q428 := Oom.fuse_both _ _ _ _ _ _ q426 Oom.dotU (Int.negSucc 0)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q427
                                                        have q429 := Oom.fuse_pos _ _ _ _ _ _ q428 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q248
                                                        have q430 := Oom.fuse_cancel _ _ _ _ _ _ q373 q388 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q431 := Oom.fuse_both _ _ _ _ _ _ q430 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                        have q432 := Oom.fuse_neg _ _ _ _ _ _ q431 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q429
                                                        let q433 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q388 Oom.dotZ)
                                                        have q434 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q388 (Oom.dot (Int.ofNat 20) q403 Oom.dotZ))))
                                                          (Oom.Miss false q433) _ q400 q424 q432
                                                        have q435 := Oom.fuse_cancel _ _ _ _ _ _ q365 q388 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q436 := Oom.fuse_both _ _ _ _ _ _ q435 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q437 := Oom.fuse_pos _ _ _ _ _ _ q436 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q434)
                                                        let q439 := Oom.L (2 ^ c.dH)
                                                        have q441 := fun (q438 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q391 (Oom.dot (Int.negSucc 0) q439 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                          (Oom.eq_bwd _ _ (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q439 q391 _ _ rfl) q438)
                                                        have q442 := Oom.fuse_right _ _ _ _ _ _ q12 q15 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                        have q443 := Oom.fuse_left _ _ _ _ _ _ q442 q439 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q444 := Oom.fuse_cancel _ _ _ _ _ _ q443 q391 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q445 := Oom.fuse_both _ _ _ _ _ _ q444 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q446 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH :))
                                                        have q449 := fun (q447 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q75 (Oom.dot (Int.negSucc 0) q90 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _
                                                          (Oom.eq_bwd _ _ (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q90 q75 _ _ rfl) q447)
                                                        have q450 := Oom.fuse_cancel _ _ _ _ _ _ q21 q15 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                        have q451 := Oom.fuse_cancel _ _ _ _ _ _ q450 q90 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q452 := Oom.fuse_both _ _ _ _ _ _ q451 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q453 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                        have q454 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q90 (Oom.dot (Int.negSucc 9) q15 Oom.dotZ))) q453
                                                        have q455 := Oom.fuse_pos _ _ _ _ _ _ q452 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q454
                                                        have q456 := Oom.fuse_left _ _ _ _ _ _ q442 q90 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q457 := Oom.fuse_cancel _ _ _ _ _ _ q456 q75 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q458 := Oom.fuse_both _ _ _ _ _ _ q457 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q459 := Oom.fuse_neg _ _ _ _ _ _ q458 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q455
                                                        have q460 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q449 q459)
                                                        have q461 := Oom.fuse_cancel _ _ _ _ _ _ q450 q75 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q462 := Oom.fuse_both _ _ _ _ _ _ q461 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q463 := Oom.fuse_pos _ _ _ _ _ _ q462 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q460
                                                        have q464 := Oom.fuse_left _ _ _ _ _ _ q442 q75 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q465 := Oom.fuse_cancel _ _ _ _ _ _ q464 q439 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q467 := Oom.fuse_neg _ _ _ _ _ _ q466 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q463
                                                        have q468 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q439 (Oom.dot (Int.negSucc 0) q75 Oom.dotZ)))) _ q446 q467
                                                        have q469 := Oom.fuse_cancel _ _ _ _ _ _ q450 q439 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q470 := Oom.fuse_both _ _ _ _ _ _ q469 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q471 := Oom.fuse_pos _ _ _ _ _ _ q470 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q468)
                                                        have q472 := Oom.fuse_neg _ _ _ _ _ _ q445 rfl rfl rfl false false q471
                                                        have q473 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q441 q472)
                                                        have q474 := Oom.fuse_pos _ _ _ _ _ _ q399 rfl rfl rfl true _ q437 q473
                                                        have q475 := Oom.fuse_neg _ _ _ _ _ _ q394 rfl rfl rfl false false q474
                                                        have q476 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q379) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                                        have q477 := Oom.fuse_right _ _ _ _ _ _ q401 q13 (Int.negSucc 19) (Int.ofNat 1) rfl
                                                        have q478 := Oom.fuse_left _ _ _ _ _ _ q477 q403 (Int.negSucc 19) (Int.negSucc 0) rfl
                                                        have q479 := Oom.fuse_cancel _ _ _ _ _ _ q478 q388 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q480 := Oom.fuse_both _ _ _ _ _ _ q479 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q483 := fun (q481 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q403 (Oom.dot (Int.negSucc 0) q409 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                          (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q409 q403 _ _ rfl) q481)
                                                        have q484 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q485 := Oom.fuse_left _ _ _ _ _ _ q484 q409 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q486 := Oom.fuse_cancel _ _ _ _ _ _ q485 q403 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q487 := Oom.fuse_both _ _ _ _ _ _ q486 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q488 := Oom.fuse_cancel _ _ _ _ _ _ q21 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q489 := Oom.fuse_cancel _ _ _ _ _ _ q488 q409 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q490 := Oom.fuse_both _ _ _ _ _ _ q489 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q491 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                                        have q492 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q409 (Oom.dot (Int.negSucc 0) q13 Oom.dotZ))) q491
                                                        have q493 := Oom.fuse_pos _ _ _ _ _ _ q490 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q492
                                                        have q494 := Oom.fuse_neg _ _ _ _ _ _ q487 rfl rfl rfl false false q493
                                                        have q495 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q483 q494)
                                                        have q496 := Oom.fuse_cancel _ _ _ _ _ _ q488 q403 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q497 := Oom.fuse_both _ _ _ _ _ _ q496 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q498 := Oom.fuse_pos _ _ _ _ _ _ q497 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q495
                                                        have q499 := Oom.fuse_neg _ _ _ _ _ _ q480 rfl rfl rfl false false q498
                                                        have q500 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q388 (Oom.dot (Int.negSucc 19) q403 Oom.dotZ)))) _ q476 q499
                                                        have q501 := Oom.fuse_right _ _ _ _ _ _ q21 q13 (Int.negSucc 19) (Int.negSucc 19) rfl
                                                        have q502 := Oom.fuse_cancel _ _ _ _ _ _ q501 q388 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q503 := Oom.fuse_both _ _ _ _ _ _ q502 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                        have q504 := Oom.fuse_pos _ _ _ _ _ _ q428 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q248
                                                        have q505 := Oom.fuse_pos _ _ _ _ _ _ q503 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q504 (Oom.FM.Forward.toHolds _ _ q500)
                                                        let q506 := Oom.dot (Int.negSucc 9) q15 (Oom.dot (Int.ofNat 20) q13 Oom.dotZ)
                                                        have q507 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q380 q506))) _ q505
                                                        have q508 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q380 (Oom.dot (Int.negSucc 0) q391 (Oom.dot (Int.ofNat 1) q388 Oom.dotZ)))))
                                                          (Oom.Miss false q433) _ q387 q475 q507
                                                        have q509 := Oom.fuse_cancel _ _ _ _ _ _ q366 q380 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q510 := Oom.fuse_both _ _ _ _ _ _ q509 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q511 := Oom.fuse_pos _ _ _ _ _ _ q510 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q508)
                                                        have q512 := Oom.fuse_left _ _ _ _ _ _ q374 q380 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q513 := Oom.fuse_cancel _ _ _ _ _ _ q512 q370 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q514 := Oom.fuse_both _ _ _ _ _ _ q513 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q515 := Oom.fuse_neg _ _ _ _ _ _ q514 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q511
                                                        have q516 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q383 q515)
                                                        have q517 := Oom.fuse_cancel _ _ _ _ _ _ q366 q370 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q518 := Oom.fuse_both _ _ _ _ _ _ q517 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q519 := Oom.fuse_pos _ _ _ _ _ _ q518 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q516
                                                        have q520 := Oom.fuse_neg _ _ _ _ _ _ q377 rfl rfl rfl true true q519
                                                        have q523 := fun (q1 : Nat.lt c.q q3) => have q372 := (fun (q369 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q370 Oom.dotZ)))) =>
                                                          And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q370 q5 _ _ rfl) q369) :); have q521 := (Oom.FM.Forward.toHolds _ _
                                                          (Oom.FM.Forward.lift1 _ _ q372 q520) :); have q522 := (Oom.fuse_pos _ _ _ _ _ _ q368 rfl rfl rfl false _ Oom.miss_zero q521 :); (Oom.FM.Forward.lift2 _ _ _ q11 q351 q364 q522 :)
                                                        have q525 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.q_eq c))
                                                        have q528 := Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.H / q379))
                                                        have q530 := fun (q526 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q380 (Oom.dot (Int.negSucc 0) q388 (Oom.dot (Int.ofNat 1) q391 Oom.dotZ)))))
                                                          (q527 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q381)) => And.left q528 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q380 _ _ _
                                                          (@Oom.Order.step _ _ q391 q388 _ _ rfl) rfl) q526) q527
                                                        have q531 := Oom.fuse_left _ _ _ _ _ _ q16 q391 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q532 := Oom.fuse_left _ _ _ _ _ _ q531 q388 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have q533 := Oom.fuse_cancel _ _ _ _ _ _ q532 q380 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q534 := Oom.fuse_both _ _ _ _ _ _ q533 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q535 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.H_eq c))
                                                        have q536 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dH :))
                                                        have q537 := Oom.fuse_left _ _ _ _ _ _ q89 q75 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q538 := Oom.fuse_cancel _ _ _ _ _ _ q537 q439 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q539 := Oom.fuse_both _ _ _ _ _ _ q538 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q540 := Oom.fuse_neg _ _ _ _ _ _ q539 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q104
                                                        have q541 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q439 (Oom.dot (Int.ofNat 1) q75 Oom.dotZ)))) _ q536 q540
                                                        have q542 := Oom.fuse_cancel _ _ _ _ _ _ q94 q439 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q543 := Oom.fuse_both _ _ _ _ _ _ q542 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q544 := Oom.fuse_pos _ _ _ _ _ _ q543 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q541)
                                                        have q545 := Oom.fuse_left _ _ _ _ _ _ q89 q439 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q546 := Oom.fuse_cancel _ _ _ _ _ _ q545 q391 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q547 := Oom.fuse_both _ _ _ _ _ _ q546 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q548 := Oom.fuse_neg _ _ _ _ _ _ q547 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q544
                                                        have q549 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q391 (Oom.dot (Int.ofNat 1) q439 Oom.dotZ)))) _ q535 q548
                                                        have q550 := Oom.fuse_cancel _ _ _ _ _ _ q94 q391 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q551 := Oom.fuse_both _ _ _ _ _ _ q550 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q552 := Oom.fuse_pos _ _ _ _ _ _ q551 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q549)
                                                        have q553 := Oom.fuse_left _ _ _ _ _ _ q84 q391 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q554 := Oom.fuse_cancel _ _ _ _ _ _ q553 q388 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q555 := Oom.fuse_both _ _ _ _ _ _ q554 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q556 := Oom.fuse_pos _ _ _ _ _ _ q555 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q552 (Oom.FM.Forward.toHolds _ _ q500)
                                                        have q557 := Oom.fuse_neg _ _ _ _ _ _ q534 rfl rfl rfl false false q556
                                                        have q558 := Oom.FM.Forward.lift2 _ _ _ q530 q557 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q381 _ q506 (@Oom.fuse_cancel _ _ _ _ _ q506 q16 q380 _ _ (@Eq.refl ℤ
                                                          (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q361)
                                                        have q559 := Oom.fuse_cancel _ _ _ _ _ _ q83 q15 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                        have q560 := Oom.fuse_cancel _ _ _ _ _ _ q559 q380 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q561 := Oom.fuse_both _ _ _ _ _ _ q560 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q562 := Oom.fuse_pos _ _ _ _ _ _ q561 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q558)
                                                        have q563 := Oom.fuse_left _ _ _ _ _ _ q16 q380 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q564 := Oom.fuse_cancel _ _ _ _ _ _ q563 q370 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q565 := Oom.fuse_both _ _ _ _ _ _ q564 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q566 := Oom.fuse_neg _ _ _ _ _ _ q565 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q562
                                                        let q571 := Oom.dot (Int.negSucc 0) q7 Oom.dotZ
                                                        have q575 := fun (q570 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q6 q571)))) (q572 : Oom.Miss false (Oom.dot
                                                          (Int.negSucc 0) Oom.dotU q571)) (q573 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q6 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q5 _ _ _ (@Oom.Order.step _ _ q7 q6 _ q571 rfl) rfl) q570) q572 q573
                                                        have q576 := Oom.fuse_left _ _ _ _ _ _ q374 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q577 := Oom.fuse_left _ _ _ _ _ _ q576 q6 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have q578 := Oom.fuse_cancel _ _ _ _ _ _ q577 q5 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q579 := Oom.fuse_both _ _ _ _ _ _ q578 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q580 := Oom.fuse_both _ _ _ _ _ _ q21 q13 (Int.negSucc 19) (Int.negSucc 1999) (Int.negSucc 2019) rfl
                                                        have q581 := Oom.fuse_left _ _ _ _ _ _ q580 q15 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                        have q582 := Oom.fuse_left _ _ _ _ _ _ q581 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q583 := Oom.fuse_cancel _ _ _ _ _ _ q582 q6 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q584 := Oom.fuse_both _ _ _ _ _ _ q583 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q585 := Oom.fuse_cancel _ _ _ _ _ _ q21 q13 (Int.negSucc 2019) (Int.ofNat 2020) rfl
                                                        have q586 := Oom.fuse_cancel _ _ _ _ _ _ q585 q15 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                        have q587 := Oom.fuse_cancel _ _ _ _ _ _ q586 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q588 := Oom.fuse_both _ _ _ _ _ _ q587 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q590 := Oom.eq_bwd _ _ (@Oom.fcard (Vec (lo c)) Pi.instFintype)
                                                        have q592 := fun (q589 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) q34 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q590)
                                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q34 q7 _ _ rfl) q589)
                                                        have q593 := Oom.fuse_right _ _ _ _ _ _ q12 q13 (Int.ofNat 2020) (Int.negSucc 2019) rfl
                                                        have q594 := Oom.fuse_right _ _ _ _ _ _ q593 q15 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                        have q595 := Oom.fuse_left _ _ _ _ _ _ q594 q34 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q596 := Oom.fuse_cancel _ _ _ _ _ _ q595 q7 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q597 := Oom.fuse_both _ _ _ _ _ _ q596 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q599 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (card_vector (lo c)))
                                                        have q601 := fun (q598 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q34 (Oom.dot (Int.negSucc 0) q299 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q599
                                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q299 q34 _ _ rfl) q598)
                                                        have q602 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ lo c :))
                                                        have q605 := fun (q603 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q290 q284))) => Oom.Laws.V_le _ _ (@Oom.eq_le _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                          (@Oom.Order.step _ _ q45 q290 _ q284 rfl) q603)
                                                        have q606 := Oom.fuse_left _ _ _ _ _ _ q593 q40 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q607 := Oom.fuse_right _ _ _ _ _ _ q606 q15 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                        have q608 := Oom.fuse_left _ _ _ _ _ _ q607 q43 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have q609 := Oom.fuse_cancel _ _ _ _ _ _ q608 q45 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q610 := Oom.fuse_both _ _ _ _ _ _ q609 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q611 := Oom.fuse_both _ _ _ _ _ _ q21 q13 (Int.negSucc 2019) (Int.ofNat 20) (Int.negSucc 1999) rfl
                                                        have q612 := Oom.fuse_left _ _ _ _ _ _ q611 q40 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q613 := Oom.fuse_cancel _ _ _ _ _ _ q612 q15 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                        have q614 := Oom.fuse_cancel _ _ _ _ _ _ q613 q43 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q615 := Oom.fuse_both _ _ _ _ _ _ q614 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q618 := fun (q616 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q43 (Oom.dot (Int.ofNat 1) q74 (Oom.dot (Int.negSucc 0) q75 Oom.dotZ))))) =>
                                                          Oom.Laws.V_sub_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q43 _ _ _ (@Oom.Order.step _ _ q75 q74 _ _ rfl) rfl) q616)
                                                        have q619 := Oom.fuse_left _ _ _ _ _ _ q374 q75 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q620 := Oom.fuse_left _ _ _ _ _ _ q619 q74 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                        have q621 := Oom.fuse_cancel _ _ _ _ _ _ q620 q43 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q622 := Oom.fuse_both _ _ _ _ _ _ q621 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q623 := Oom.fuse_left _ _ _ _ _ _ q365 q15 (Int.ofNat 10) (Int.ofNat 10) rfl
                                                        have q624 := Oom.fuse_left _ _ _ _ _ _ q623 q75 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q625 := Oom.fuse_cancel _ _ _ _ _ _ q624 q74 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q626 := Oom.fuse_both _ _ _ _ _ _ q625 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q627 := Oom.Laws.V_le _ _ (Oom.eq_le (hi c) _ (@Eq.refl ℕ (20 * c.dp)))
                                                        have q628 := Oom.fuse_left _ _ _ _ _ _ q373 q106 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q629 := Oom.fuse_cancel _ _ _ _ _ _ q628 q74 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q630 := Oom.fuse_both _ _ _ _ _ _ q629 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q631 := Oom.fuse_cancel _ _ _ _ _ _ q365 q106 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have q632 := Oom.fuse_both _ _ _ _ _ _ q631 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q633 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (20 * c.dp)) _ (@Eq.refl ℕ 20)
                                                        have q634 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q106 (Oom.dot (Int.ofNat 20) q13 Oom.dotZ))) q633
                                                        have q635 := Oom.fuse_pos _ _ _ _ _ _ q632 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q634
                                                        have q636 := Oom.fuse_neg _ _ _ _ _ _ q630 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q635
                                                        have q637 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q74 (Oom.dot (Int.ofNat 1) q106 Oom.dotZ)))) _ q627 q636
                                                        have q638 := Oom.fuse_pos _ _ _ _ _ _ q626 rfl rfl rfl true _ q463 (Oom.FM.Forward.toHolds _ _ q637)
                                                        have q639 := Oom.fuse_neg _ _ _ _ _ _ q622 rfl rfl rfl false false q638
                                                        have q640 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q618 q639)
                                                        have q641 := Oom.fuse_pos _ _ _ _ _ _ q615 rfl rfl rfl true _ q339 q640
                                                        have q642 := Oom.fuse_neg _ _ _ _ _ _ q610 rfl rfl rfl false false q641
                                                        have q643 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q45 (Oom.dot (Int.negSucc 0) q43 (Oom.dot (Int.ofNat 1) q40 Oom.dotZ))))) _
                                                          (@Oom.Laws.V_sub_lo _ _ _ rfl) q642
                                                        have q644 := Oom.fuse_cancel _ _ _ _ _ _ q586 q45 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q645 := Oom.fuse_both _ _ _ _ _ _ q644 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q646 := Oom.fuse_pos _ _ _ _ _ _ q645 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q643)
                                                        have q647 := Oom.fuse_left _ _ _ _ _ _ q594 q45 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q648 := Oom.fuse_cancel _ _ _ _ _ _ q647 q290 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q649 := Oom.fuse_both _ _ _ _ _ _ q648 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q650 := Oom.fuse_neg _ _ _ _ _ _ q649 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q646
                                                        have q651 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q605 q650)
                                                        have q652 := Oom.fuse_cancel _ _ _ _ _ _ q586 q290 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q653 := Oom.fuse_both _ _ _ _ _ _ q652 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q654 := Oom.fuse_pos _ _ _ _ _ _ q653 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q651
                                                        have q655 := Oom.fuse_left _ _ _ _ _ _ q594 q290 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q656 := Oom.fuse_cancel _ _ _ _ _ _ q655 q299 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q657 := Oom.fuse_both _ _ _ _ _ _ q656 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q658 := Oom.fuse_neg _ _ _ _ _ _ q657 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q654
                                                        have q659 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q299 (Oom.dot (Int.negSucc 0) q290 Oom.dotZ)))) _ q602 q658
                                                        have q660 := Oom.fuse_cancel _ _ _ _ _ _ q586 q299 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q661 := Oom.fuse_both _ _ _ _ _ _ q660 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q662 := Oom.fuse_pos _ _ _ _ _ _ q661 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q659)
                                                        have q663 := Oom.fuse_left _ _ _ _ _ _ q594 q299 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q664 := Oom.fuse_cancel _ _ _ _ _ _ q663 q34 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q665 := Oom.fuse_both _ _ _ _ _ _ q664 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q666 := Oom.fuse_neg _ _ _ _ _ _ q665 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q662
                                                        have q667 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q601 q666)
                                                        have q668 := Oom.fuse_cancel _ _ _ _ _ _ q586 q34 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q669 := Oom.fuse_both _ _ _ _ _ _ q668 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q670 := Oom.fuse_pos _ _ _ _ _ _ q669 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q667
                                                        have q671 := Oom.fuse_neg _ _ _ _ _ _ q597 rfl rfl rfl false false q670
                                                        have q672 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q592 q671)
                                                        have q673 := Oom.fuse_pos _ _ _ _ _ _ q588 rfl rfl rfl true _ Oom.miss_zero q672
                                                        have q676 := fun (q674 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q320 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ (L c)
                                                          (@Eq.refl ℕ (2 ^ block c :))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q320 q6 _ _ rfl) q674)
                                                        have q677 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ block c :))
                                                        have q678 := Oom.fuse_left _ _ _ _ _ _ q58 q40 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q679 := Oom.fuse_cancel _ _ _ _ _ _ q678 q320 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q680 := Oom.fuse_both _ _ _ _ _ _ q679 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q681 := Oom.fuse_neg _ _ _ _ _ _ q680 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q72
                                                        have q682 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q320 (Oom.dot (Int.negSucc 0) q40 Oom.dotZ)))) _ q677 q681
                                                        have q683 := Oom.fuse_cancel _ _ _ _ _ _ q62 q320 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q684 := Oom.fuse_both _ _ _ _ _ _ q683 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have q685 := Oom.fuse_pos _ _ _ _ _ _ q684 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q682)
                                                        have q686 := Oom.fuse_left _ _ _ _ _ _ q58 q320 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q687 := Oom.fuse_cancel _ _ _ _ _ _ q686 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have q688 := Oom.fuse_both _ _ _ _ _ _ q687 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q689 := Oom.fuse_neg _ _ _ _ _ _ q688 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q685
                                                        have q690 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q676 q689)
                                                        have q691 := Oom.fuse_pos _ _ _ _ _ _ q584 rfl rfl rfl true _ q673 q690
                                                        have q692 := Oom.fuse_neg _ _ _ _ _ _ q579 rfl rfl rfl false false q691
                                                        have q693 := Oom.fuse_right _ _ _ _ _ _ q21 q13 (Int.ofNat 2020) (Int.ofNat 2020) rfl
                                                        have q694 := Oom.fuse_right _ _ _ _ _ _ q693 q15 (Int.negSucc 9) (Int.negSucc 9) rfl
                                                        have q695 := Oom.fuse_cancel _ _ _ _ _ _ q694 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q696 := Oom.fuse_both _ _ _ _ _ _ q695 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have q697 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999997980)
                                                          (Int.ofNat 9999999999999997980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                        have q698 := Oom.fuse_cancel _ _ _ _ _ _ q697 q13 (Int.negSucc 9999999999999997979) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q699 := @Eq.refl ℤ (Int.negSucc 9999999999999997980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        have q700 := Oom.fuse_both _ _ _ _ _ _ q698 Oom.dotU (Int.negSucc 0)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q699
                                                        have q701 := Oom.fuse_pos _ _ _ _ _ _ q700 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q248
                                                        have q702 := Oom.fuse_both _ _ _ _ _ _ q352 q13 (Int.ofNat 2020) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999997979) rfl
                                                        have q703 := Oom.fuse_cancel _ _ _ _ _ _ q702 q15 (Int.negSucc 9) (Int.ofNat 1) rfl
                                                        have q704 := Oom.fuse_both _ _ _ _ _ _ q703 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have q705 := Oom.fuse_pos _ _ _ _ _ _ q704 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q701 q268
                                                        have q706 := Oom.fuse_pos _ _ _ _ _ _ q696 rfl rfl rfl false _ q705 q672
                                                        let q707 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 q506)
                                                        have q708 := Oom.FM.Forward.constImp (Oom.Miss false q707) _ q706
                                                        have q709 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                        have q710 := Oom.fuse_cancel _ _ _ _ _ _ q709 q13 (Int.negSucc 1999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q711 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        have q712 := Oom.fuse_both _ _ _ _ _ _ q710 Oom.dotU (Int.negSucc 0)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q711
                                                        have q713 := Oom.fuse_pos _ _ _ _ _ _ q712 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q248
                                                        have q714 := Oom.fuse_right _ _ _ _ _ _ q21 q13 (Int.negSucc 1999) (Int.negSucc 1999) rfl
                                                        have q715 := Oom.fuse_cancel _ _ _ _ _ _ q714 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have q716 := Oom.fuse_both _ _ _ _ _ _ q715 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                        have q717 := Oom.fuse_pos _ _ _ _ _ _ q716 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q713 q690
                                                        have q718 := Oom.FM.Forward.constImp (Oom.Miss false q707) _ q717
                                                        have q719 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q575 q692 q708 q718)
                                                        have q720 := Oom.fuse_pos _ _ _ _ _ _ q368 rfl rfl rfl true _ Oom.miss_zero q719
                                                        have q721 := Oom.fuse_left _ _ _ _ _ _ q374 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have q722 := Oom.fuse_cancel _ _ _ _ _ _ q721 q370 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q723 := Oom.fuse_both _ _ _ _ _ _ q722 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have q724 := Oom.fuse_neg _ _ _ _ _ _ q723 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q720
                                                        have q728 := fun (q524 : Nat.lt q3 c.q) => have q569 := (fun (q567 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q370 q9))) => And.left
                                                          (Oom.Laws.L_ltRow _ _ q524) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q5 q370 _ q9 rfl) q567) :); have q725 := (Oom.FM.Forward.toHolds _ _
                                                          (Oom.FM.Forward.lift1 _ _ q569 q724) :); have q726 := (Oom.fuse_pos _ _ _ _ _ _ q518 rfl rfl rfl false _ Oom.miss_zero q725 :);
                                                          (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q370 (Oom.dot (Int.ofNat 1) q380 Oom.dotZ)))) _ q525 q566 q726 :)
                                                        exact Nat.le_antisymm (Nat.le_of_not_gt q523) (Nat.le_of_not_gt q728))
  unfold extTime letterTime
  rw [Fintype.sum_prod_type, ← sum_const_nat (fun _ _ => rfl), wired, sum_filter,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : (w.ext (v, j)).isSome
  · simpa [e] using h
  · simp [e]

/-- Computes scanned sign product whenever query charges fit. -/
def Computes (p : c.Processor) : Prop :=
  ∀ y : Inbox c, (∀ i, w.time k i y ≤ maxLap c) →
    (∑ i, w.time k i y) ≤ 8 * (w.ports.size.val + 1) * c.q →
    p.eval (w.ports.size.val + 1) y = ∏ i, w.sign k i y

lemma computes : ∃ p, w.Computes k p := by
  obtain ⟨p, h⟩ := scan_sign _ _ (w.sign_read k) (by (set_option backward.isDefEq.respectTransparency false in
                                                      have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                      let q3 := Oom.V c.dp
                                                      have q4 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 1999) (Int.ofNat 2000) rfl
                                                      let q5 := Oom.V c.dJ
                                                      have q6 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      let q7 := Oom.L (Nat.card (Vec f.n) * Nat.card (Vec (lo c)))
                                                      have q8 := Oom.fuse_left _ _ _ _ _ _ q6 q7 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      let q9 := Oom.L (Nat.card (Vec f.n × Vec (lo c)))
                                                      have q10 := Oom.fuse_cancel _ _ _ _ _ _ q8 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q11 := Oom.fuse_both _ _ _ _ _ _ q10 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                      have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q3 (Int.ofNat 2000) (Int.negSucc 1999) rfl
                                                      have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q5 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      let q18 := Oom.L (Nat.card (Vec (lo c)))
                                                      let q19 := Oom.L (Nat.card (Vec f.n))
                                                      have q22 := fun (q17 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q7 (Oom.dot (Int.ofNat 1) q18 (Oom.dot (Int.ofNat 1) q19 Oom.dotZ)))))
                                                        (q20 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q7 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                        (@Oom.Order.ins _ q7 _ _ _ (@Oom.Order.step _ _ q19 q18 _ _ rfl) rfl) q17) q20
                                                      have q23 := Oom.fuse_left _ _ _ _ _ _ q6 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q24 := Oom.fuse_left _ _ _ _ _ _ q23 q18 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                      have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q7 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q27 := Oom.fuse_both _ _ _ _ _ _ q12 q3 (Int.ofNat 2000) (Int.negSucc 2019) (Int.negSucc 19) rfl
                                                      have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q5 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q29 := Oom.fuse_left _ _ _ _ _ _ q28 q19 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q18 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q32 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector f.n))
                                                      have q33 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.ofNat 20) (Int.negSucc 19) rfl
                                                      let q34 := Oom.L (2 ^ f.n)
                                                      have q35 := Oom.fuse_left _ _ _ _ _ _ q33 q34 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 q19 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q38 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ f.n :))
                                                      have q39 := Oom.Laws.V_le _ _ (Oom.eq_le (hi c) _ (@Eq.refl ℕ (20 * c.dp)))
                                                      have q40 := Oom.fuse_cancel _ _ _ _ _ _ q12 q3 (Int.negSucc 19) (Int.ofNat 20) rfl
                                                      let q41 := Oom.V (20 * c.dp)
                                                      have q42 := Oom.fuse_cancel _ _ _ _ _ _ q40 q41 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q44 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (20 * c.dp)) _ (@Eq.refl ℕ 20)
                                                      have q45 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q41 (Oom.dot (Int.ofNat 20) q3 Oom.dotZ))) q44
                                                      have q46 := Oom.fuse_pos _ _ _ _ _ _ q43 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q45
                                                      have q47 := Oom.fuse_left _ _ _ _ _ _ q33 q41 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      let q48 := Oom.V (hi c)
                                                      have q49 := Oom.fuse_cancel _ _ _ _ _ _ q47 q48 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q51 := Oom.fuse_neg _ _ _ _ _ _ q50 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q46
                                                      have q52 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q48 (Oom.dot (Int.ofNat 1) q41 Oom.dotZ)))) _ q39 q51
                                                      have q53 := Oom.fuse_cancel _ _ _ _ _ _ q40 q48 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q55 := Oom.fuse_pos _ _ _ _ _ _ q54 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q52)
                                                      have q56 := Oom.fuse_left _ _ _ _ _ _ q33 q48 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 (Oom.V f.n) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q59 := Oom.fuse_neg _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q55
                                                      have q60 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V f.n) (Oom.dot (Int.ofNat 1) q48 Oom.dotZ)))) _ (Oom.Laws.V_le _ _
                                                        (@Format.high c f)) q59
                                                      have q61 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.V f.n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q63 := Oom.fuse_pos _ _ _ _ _ _ q62 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q60)
                                                      have q64 := Oom.fuse_left _ _ _ _ _ _ q33 (Oom.V f.n) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 q34 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q67 := Oom.fuse_neg _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q63
                                                      have q68 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q34 (Oom.dot (Int.ofNat 1) (Oom.V f.n) Oom.dotZ)))) _ q38 q67
                                                      have q69 := Oom.fuse_cancel _ _ _ _ _ _ q40 q34 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q71 := Oom.fuse_pos _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q68)
                                                      have q72 := Oom.fuse_neg _ _ _ _ _ _ q37 rfl rfl rfl false false q71
                                                      have q73 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) q34 Oom.dotZ)))) _ q32 q72
                                                      have q74 := Oom.fuse_cancel _ _ _ _ _ _ q40 q19 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q76 := Oom.fuse_pos _ _ _ _ _ _ q75 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q73)
                                                      have q77 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector (lo c)))
                                                      have q78 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 2019) (Int.ofNat 2020) rfl
                                                      have q79 := Oom.fuse_right _ _ _ _ _ _ q78 q5 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      let q80 := Oom.L (2 ^ lo c)
                                                      have q81 := Oom.fuse_left _ _ _ _ _ _ q79 q80 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q82 := Oom.fuse_cancel _ _ _ _ _ _ q81 q18 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q84 := Oom.fuse_cancel _ _ _ _ _ _ q12 q3 (Int.ofNat 2020) (Int.negSucc 2019) rfl
                                                      have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q5 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 q80 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q88 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ lo c :))
                                                      let q90 := Oom.V (c.dH - hi c - block c)
                                                      let q91 := Oom.V (block c)
                                                      let q92 := Oom.V (c.dH - hi c)
                                                      have q95 := fun (q89 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q90 (Oom.dot (Int.negSucc 0) q91 (Oom.dot (Int.ofNat 1) q92 Oom.dotZ)))))
                                                        (q93 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q90 Oom.dotZ))) => Oom.Laws.V_sub_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q90 _ _ _
                                                        (@Oom.Order.step _ _ q92 q91 _ _ rfl) rfl) q89) q93
                                                      have q96 := Oom.fuse_left _ _ _ _ _ _ q79 q92 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q97 := Oom.fuse_left _ _ _ _ _ _ q96 q91 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q98 := Oom.fuse_cancel _ _ _ _ _ _ q97 q90 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q100 := Oom.fuse_both _ _ _ _ _ _ q12 q3 (Int.ofNat 2020) (Int.negSucc 1999) (Int.ofNat 20) rfl
                                                      have q101 := Oom.fuse_left _ _ _ _ _ _ q100 q5 (Int.negSucc 9) (Int.negSucc 9) rfl
                                                      have q102 := Oom.fuse_left _ _ _ _ _ _ q101 q92 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 q91 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q105 := Oom.fuse_cancel _ _ _ _ _ _ q12 q3 (Int.ofNat 20) (Int.negSucc 19) rfl
                                                      have q106 := Oom.fuse_cancel _ _ _ _ _ _ q105 q5 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q107 := Oom.fuse_cancel _ _ _ _ _ _ q106 q92 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      let q110 := Oom.V c.dH
                                                      have q113 := fun (q109 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q92 (Oom.dot (Int.negSucc 0) q48 (Oom.dot (Int.ofNat 1) q110 Oom.dotZ)))))
                                                        (q111 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q92 Oom.dotZ))) => Oom.Laws.V_sub_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q92 _ _ _
                                                        (@Oom.Order.step _ _ q110 q48 _ _ rfl) rfl) q109) q111
                                                      have q114 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 19) (Int.ofNat 20) rfl
                                                      have q115 := Oom.fuse_right _ _ _ _ _ _ q114 q5 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      have q116 := Oom.fuse_left _ _ _ _ _ _ q115 q110 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q117 := Oom.fuse_left _ _ _ _ _ _ q116 q48 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q118 := Oom.fuse_cancel _ _ _ _ _ _ q117 q92 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q120 := Oom.fuse_left _ _ _ _ _ _ q105 q5 (Int.negSucc 9) (Int.negSucc 9) rfl
                                                      have q121 := Oom.fuse_left _ _ _ _ _ _ q120 q110 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q122 := Oom.fuse_cancel _ _ _ _ _ _ q121 q48 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q124 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
                                                      have q125 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      let q126 := Oom.V (10 * c.dJ)
                                                      have q127 := Oom.fuse_left _ _ _ _ _ _ q125 q126 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q128 := Oom.fuse_cancel _ _ _ _ _ _ q127 q110 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q130 := Oom.fuse_cancel _ _ _ _ _ _ q12 q5 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 q126 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q133 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                      have q134 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q126 (Oom.dot (Int.ofNat 10) q5 Oom.dotZ))) q133
                                                      have q135 := Oom.fuse_pos _ _ _ _ _ _ q132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q134
                                                      have q136 := Oom.fuse_neg _ _ _ _ _ _ q129 rfl rfl rfl false false q135
                                                      have q137 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q110 (Oom.dot (Int.ofNat 1) q126 Oom.dotZ)))) _ q124 q136
                                                      have q138 := Oom.fuse_cancel _ _ _ _ _ _ q130 q110 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q140 := Oom.fuse_pos _ _ _ _ _ _ q139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q137)
                                                      have q143 := fun (q141 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q48 (Oom.dot (Int.negSucc 0) q41 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ (hi c)
                                                        (@Eq.refl ℕ (20 * c.dp))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q41 q48 _ _ rfl) q141)
                                                      have q144 := Oom.fuse_left _ _ _ _ _ _ q114 q41 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q145 := Oom.fuse_cancel _ _ _ _ _ _ q144 q48 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q147 := Oom.fuse_cancel _ _ _ _ _ _ q105 q41 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q149 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (20 * c.dp)) _ (@Eq.refl ℕ 20)
                                                      have q150 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q41 (Oom.dot (Int.negSucc 19) q3 Oom.dotZ))) q149
                                                      have q151 := Oom.fuse_pos _ _ _ _ _ _ q148 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q150
                                                      have q152 := Oom.fuse_neg _ _ _ _ _ _ q146 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q151
                                                      have q153 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q143 q152)
                                                      have q154 := Oom.fuse_pos _ _ _ _ _ _ q123 rfl rfl rfl true _ q140 q153
                                                      have q155 := Oom.fuse_neg _ _ _ _ _ _ q119 rfl rfl rfl false false q154
                                                      have q156 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10)
                                                      have q157 := Oom.fuse_right _ _ _ _ _ _ q156 q3 (Int.negSucc 19) (Int.ofNat 2) rfl
                                                      have q158 := Oom.fuse_right _ _ _ _ _ _ q157 q5 (Int.ofNat 10) (Int.negSucc 0) rfl
                                                      have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 q92 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q161 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999998)
                                                      have q162 := Oom.fuse_both _ _ _ _ _ _ q161 q3 (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q163 := Oom.fuse_cancel _ _ _ _ _ _ q162 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q164 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      let q166 := Oom.V (shield 1000000000000000000 * c.S)
                                                      have q168 := fun (q165 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3 (Oom.dot (Int.negSucc 0) q166 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q166 q3 _ _ rfl) q165)
                                                      have q169 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                      have q170 := Oom.fuse_left _ _ _ _ _ _ q169 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q171 := Oom.fuse_cancel _ _ _ _ _ _ q170 q166 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q172 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q173 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.ofNat 0)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q172
                                                      let q175 := Oom.V (shield 1000000000000000000 * c.dS)
                                                      have q177 := fun (q174 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q175 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                        (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q175 _ _ _ rfl) q174)
                                                      let q179 := Oom.V (shield 1000000000000000000 * c.R)
                                                      have q181 := fun (q178 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q179 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                        (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q179 _ _ _ rfl) q178)
                                                      let q183 := Oom.V (shield 1000000000000000000 * c.R0)
                                                      have q185 := fun (q182 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q183 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                        (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q183 _ _ _ rfl) q182)
                                                      have q186 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      let q189 := Oom.V (shield 1000000000000000000 * c.M)
                                                      have q191 := fun (q188 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q189 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                        (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q189 _ _ _ rfl) q188)
                                                      have q192 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                      have q196 := fun (q194 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                        Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q194)
                                                      have q197 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                      have q198 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q197)
                                                      have q199 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q200 := Oom.fuse_both _ _ _ _ _ _ q199 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                      have q201 := Oom.fuse_pos _ _ _ _ _ _ q200 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q198
                                                      have q202 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                      have q205 := Oom.fuse_neg _ _ _ _ _ _ q204 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q201
                                                      have q206 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q196 q205)
                                                      have q207 := Oom.fuse_pos _ _ _ _ _ _ q193 rfl rfl rfl true _ Oom.miss_zero q206
                                                      have q208 := Oom.fuse_left _ _ _ _ _ _ q169 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q209 := Oom.fuse_cancel _ _ _ _ _ _ q208 q189 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q210 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                      have q211 := Oom.fuse_both _ _ _ _ _ _ q209 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q210
                                                      have q212 := Oom.fuse_neg _ _ _ _ _ _ q211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q207
                                                      have q213 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q189 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q212
                                                      have q214 := Oom.fuse_cancel _ _ _ _ _ _ q12 q189 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q216 := Oom.fuse_pos _ _ _ _ _ _ q215 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q213)
                                                      have q217 := Oom.fuse_left _ _ _ _ _ _ q2 q189 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q218 := Oom.fuse_cancel _ _ _ _ _ _ q217 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q210
                                                      have q220 := Oom.fuse_neg _ _ _ _ _ _ q219 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q216
                                                      have q221 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q191 q220)
                                                      have q222 := Oom.fuse_pos _ _ _ _ _ _ q187 rfl rfl rfl true _ Oom.miss_zero q221
                                                      have q223 := Oom.fuse_left _ _ _ _ _ _ q169 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q224 := Oom.fuse_cancel _ _ _ _ _ _ q223 q183 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q225 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                      have q226 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000) q225
                                                      have q227 := Oom.fuse_neg _ _ _ _ _ _ q226 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q222
                                                      have q228 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q183 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q227
                                                      have q229 := Oom.fuse_cancel _ _ _ _ _ _ q12 q183 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q230 := Oom.fuse_both _ _ _ _ _ _ q229 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q231 := Oom.fuse_pos _ _ _ _ _ _ q230 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q228)
                                                      have q232 := Oom.fuse_left _ _ _ _ _ _ q2 q183 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q233 := Oom.fuse_cancel _ _ _ _ _ _ q232 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q225
                                                      have q235 := Oom.fuse_neg _ _ _ _ _ _ q234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q231
                                                      have q236 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q185 q235)
                                                      have q237 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q239 := Oom.fuse_pos _ _ _ _ _ _ q238 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q236
                                                      have q240 := Oom.fuse_left _ _ _ _ _ _ q169 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q241 := Oom.fuse_cancel _ _ _ _ _ _ q240 q179 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q242 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q243 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q242
                                                      have q244 := Oom.fuse_neg _ _ _ _ _ _ q243 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q239
                                                      have q245 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q179 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q244
                                                      have q246 := Oom.fuse_cancel _ _ _ _ _ _ q12 q179 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q247 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q248 := Oom.fuse_pos _ _ _ _ _ _ q247 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q245)
                                                      have q249 := Oom.fuse_left _ _ _ _ _ _ q2 q179 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q250 := Oom.fuse_cancel _ _ _ _ _ _ q249 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q251 := Oom.fuse_both _ _ _ _ _ _ q250 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q242
                                                      have q252 := Oom.fuse_neg _ _ _ _ _ _ q251 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q248
                                                      have q253 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q181 q252)
                                                      have q254 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q255 := Oom.fuse_both _ _ _ _ _ _ q254 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q256 := Oom.fuse_pos _ _ _ _ _ _ q255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q253
                                                      have q257 := Oom.fuse_left _ _ _ _ _ _ q169 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q258 := Oom.fuse_cancel _ _ _ _ _ _ q257 q175 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q259 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q260 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q259
                                                      have q261 := Oom.fuse_neg _ _ _ _ _ _ q260 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q256
                                                      have q262 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q175 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q261
                                                      have q263 := Oom.fuse_cancel _ _ _ _ _ _ q12 q175 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q264 := Oom.fuse_both _ _ _ _ _ _ q263 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q265 := Oom.fuse_pos _ _ _ _ _ _ q264 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q262)
                                                      have q266 := Oom.fuse_left _ _ _ _ _ _ q2 q175 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q267 := Oom.fuse_cancel _ _ _ _ _ _ q266 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q268 := Oom.fuse_both _ _ _ _ _ _ q267 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q259
                                                      have q269 := Oom.fuse_neg _ _ _ _ _ _ q268 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q265
                                                      have q270 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q177 q269)
                                                      have q271 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q272 := Oom.fuse_both _ _ _ _ _ _ q271 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q273 := Oom.fuse_pos _ _ _ _ _ _ q272 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q270
                                                      have q274 := Oom.fuse_neg _ _ _ _ _ _ q173 rfl rfl rfl false false q273
                                                      have q275 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q166 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q274
                                                      have q276 := Oom.fuse_cancel _ _ _ _ _ _ q12 q166 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q277 := Oom.fuse_both _ _ _ _ _ _ q276 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                      have q278 := Oom.fuse_pos _ _ _ _ _ _ q277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q275)
                                                      have q279 := Oom.fuse_left _ _ _ _ _ _ q2 q166 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q280 := Oom.fuse_cancel _ _ _ _ _ _ q279 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q281 := Oom.fuse_both _ _ _ _ _ _ q280 Oom.dotU (Int.ofNat 0)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                        (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q172
                                                      have q282 := Oom.fuse_neg _ _ _ _ _ _ q281 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q278
                                                      have q283 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q168 q282)
                                                      have q284 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q285 := Oom.fuse_cancel _ _ _ _ _ _ q284 q3 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q286 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                      have q287 := Oom.fuse_both _ _ _ _ _ _ q285 Oom.dotU (Int.ofNat 0)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q286
                                                      have q288 := Oom.fuse_pos _ _ _ _ _ _ q287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q283
                                                      let q290 := Oom.V (shield 1000000000000000000 * c.dp)
                                                      have q292 := fun (q289 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q290 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q290 q5 _ _ rfl) q289)
                                                      have q293 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                      have q294 := Oom.fuse_left _ _ _ _ _ _ q293 q290 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q295 := Oom.fuse_cancel _ _ _ _ _ _ q294 q5 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q297 := Oom.fuse_cancel _ _ _ _ _ _ q12 q3 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                      have q298 := Oom.fuse_cancel _ _ _ _ _ _ q297 q290 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q300 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q290 (Oom.dot (Int.negSucc 999999999999999999) q3 Oom.dotZ)))
                                                        (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                      have q301 := Oom.fuse_pos _ _ _ _ _ _ q299 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q300
                                                      have q302 := Oom.fuse_neg _ _ _ _ _ _ q296 rfl rfl rfl false false q301
                                                      have q303 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q292 q302)
                                                      have q304 := Oom.fuse_pos _ _ _ _ _ _ q164 rfl rfl rfl true _ q288 q303
                                                      have q305 := Oom.fuse_neg _ _ _ _ _ _ q160 rfl rfl rfl false false q304
                                                      have q306 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q113 q155 q305)
                                                      have q307 := Oom.fuse_pos _ _ _ _ _ _ q108 rfl rfl rfl true _ Oom.miss_zero q306
                                                      let q309 := Oom.V (shield 2000 * c.dp)
                                                      have q310 := Oom.eq_le _ (block c) (@Eq.refl ℕ (shield 2000 * c.dp))
                                                      have q312 := fun (q308 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q91 (Oom.dot (Int.negSucc 0) q309 Oom.dotZ)))) => Oom.Laws.V_le _ _ q310
                                                        (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q309 q91 _ _ rfl) q308)
                                                      have q313 := Oom.fuse_cancel _ _ _ _ _ _ q13 q309 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q314 := Oom.fuse_both _ _ _ _ _ _ q313 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q315 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 2000 * c.dp)) _ (shield_eq 2000)
                                                      have q316 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q309 (Oom.dot (Int.negSucc 1999) q3 Oom.dotZ))) q315
                                                      have q317 := Oom.fuse_pos _ _ _ _ _ _ q314 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q316
                                                      have q318 := Oom.fuse_left _ _ _ _ _ _ q4 q309 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q319 := Oom.fuse_cancel _ _ _ _ _ _ q318 q91 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q321 := Oom.fuse_neg _ _ _ _ _ _ q320 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q317
                                                      have q322 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q312 q321)
                                                      have q323 := Oom.fuse_pos _ _ _ _ _ _ q104 rfl rfl rfl true _ q307 q322
                                                      have q324 := Oom.fuse_neg _ _ _ _ _ _ q99 rfl rfl rfl false false q323
                                                      have q325 := Oom.fuse_right _ _ _ _ _ _ q156 q3 (Int.negSucc 2019) (Int.ofNat 202) rfl
                                                      have q326 := Oom.fuse_right _ _ _ _ _ _ q325 q5 (Int.ofNat 10) (Int.negSucc 0) rfl
                                                      have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 q90 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q329 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999798)
                                                      have q330 := Oom.fuse_both _ _ _ _ _ _ q329 q3 (Int.ofNat 202) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                      have q331 := Oom.fuse_cancel _ _ _ _ _ _ q330 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q333 := Oom.fuse_pos _ _ _ _ _ _ q332 rfl rfl rfl true _ q288 q303
                                                      have q334 := Oom.fuse_neg _ _ _ _ _ _ q328 rfl rfl rfl false false q333
                                                      have q335 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q95 q324 q334)
                                                      have q336 := Oom.fuse_cancel _ _ _ _ _ _ q85 q90 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q337 := Oom.fuse_both _ _ _ _ _ _ q336 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q338 := Oom.fuse_pos _ _ _ _ _ _ q337 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q335
                                                      have q339 := Oom.fuse_left _ _ _ _ _ _ q79 q90 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q340 := Oom.fuse_cancel _ _ _ _ _ _ q339 (Oom.V (lo c)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q342 := Oom.fuse_neg _ _ _ _ _ _ q341 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q338
                                                      have q343 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (lo c)) (Oom.dot (Int.ofNat 1) q90 Oom.dotZ)))) _ (@Oom.Laws.V_le _ _
                                                        (@Oom.eq_le _ _ rfl)) q342
                                                      have q344 := Oom.fuse_cancel _ _ _ _ _ _ q85 (Oom.V (lo c)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q345 := Oom.fuse_both _ _ _ _ _ _ q344 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q346 := Oom.fuse_pos _ _ _ _ _ _ q345 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q343)
                                                      have q347 := Oom.fuse_left _ _ _ _ _ _ q79 (Oom.V (lo c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q348 := Oom.fuse_cancel _ _ _ _ _ _ q347 q80 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q349 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q350 := Oom.fuse_neg _ _ _ _ _ _ q349 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q346
                                                      have q351 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q80 (Oom.dot (Int.ofNat 1) (Oom.V (lo c)) Oom.dotZ)))) _ q88 q350
                                                      have q352 := Oom.fuse_pos _ _ _ _ _ _ q87 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q351)
                                                      have q353 := Oom.fuse_neg _ _ _ _ _ _ q83 rfl rfl rfl false false q352
                                                      have q354 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q18 (Oom.dot (Int.ofNat 1) q80 Oom.dotZ)))) _ q77 q353
                                                      have q355 := Oom.fuse_pos _ _ _ _ _ _ q31 rfl rfl rfl true _ q76 (Oom.FM.Forward.toHolds _ _ q354)
                                                      have q356 := Oom.fuse_neg _ _ _ _ _ _ q26 rfl rfl rfl false false q355
                                                      have q357 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
                                                      have q358 := Oom.fuse_both _ _ _ _ _ _ q357 q3 (Int.ofNat 2000) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999997999) rfl
                                                      have q359 := Oom.fuse_cancel _ _ _ _ _ _ q358 q5 (Int.negSucc 9) (Int.ofNat 1) rfl
                                                      have q360 := Oom.fuse_both _ _ _ _ _ _ q359 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q361 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999998000)
                                                        (Int.ofNat 9999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q362 := Oom.fuse_cancel _ _ _ _ _ _ q361 q3 (Int.negSucc 9999999999999997999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q363 := @Eq.refl ℤ (Int.negSucc 9999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q364 := Oom.fuse_both _ _ _ _ _ _ q362 Oom.dotU (Int.negSucc 0)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q363
                                                      have q365 := Oom.fuse_pos _ _ _ _ _ _ q364 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q283
                                                      have q366 := Oom.fuse_pos _ _ _ _ _ _ q360 rfl rfl rfl true _ q365 q303
                                                      have q367 := Oom.fuse_cancel _ _ _ _ _ _ q6 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q368 := Oom.fuse_both _ _ _ _ _ _ q367 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q369 := Oom.fuse_neg _ _ _ _ _ _ q368 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q366
                                                      have q370 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q22 q356 q369)
                                                      have q371 := Oom.fuse_pos _ _ _ _ _ _ q16 rfl rfl rfl true _ Oom.miss_zero q370
                                                      have q372 := Oom.fuse_neg _ _ _ _ _ _ q11 rfl rfl rfl false false q371
                                                      have q373 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1980)
                                                      have q374 := Oom.fuse_both _ _ _ _ _ _ q373 q3 (Int.negSucc 1999) (Int.ofNat 20) (Int.negSucc 0) rfl
                                                      have q375 := Oom.fuse_cancel _ _ _ _ _ _ q374 q5 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      have q376 := Oom.fuse_cancel _ _ _ _ _ _ q375 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q377 := Oom.fuse_both _ _ _ _ _ _ q376 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q381 := Oom.fuse_right _ _ _ _ _ _ q33 q5 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q382 := Oom.fuse_left _ _ _ _ _ _ q381 (Oom.L c.q) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q383 := Oom.fuse_cancel _ _ _ _ _ _ q382 q9 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q384 := Oom.fuse_both _ _ _ _ _ _ q383 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      let q386 := Oom.L (c.H / c.p ^ 20)
                                                      have q388 := fun (q385 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.q) (Oom.dot (Int.negSucc 0) q386 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                        (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.q_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q386 _ _ _ rfl) q385)
                                                      have q389 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                                      have q390 := Oom.binary_eq _ _ (Scale.H_eq c) (Binary.pow c.dH q389)
                                                      have q391 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q389)
                                                      have q392 := Oom.Laws.L_div_exact _ _ _ rfl q390 (Binary.pow 20 q391)
                                                      let q393 := Oom.L (c.p ^ 20)
                                                      have q394 := Oom.fuse_left _ _ _ _ _ _ q33 q393 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q395 := Oom.fuse_right _ _ _ _ _ _ q394 q5 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q396 := Oom.fuse_left _ _ _ _ _ _ q395 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                      have q397 := Oom.fuse_cancel _ _ _ _ _ _ q396 q386 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q398 := Oom.fuse_both _ _ _ _ _ _ q397 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q399 := Oom.fuse_left _ _ _ _ _ _ q12 q3 (Int.negSucc 19) (Int.negSucc 19) rfl
                                                      have q400 := Oom.fuse_left _ _ _ _ _ _ q399 q393 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q401 := Oom.fuse_cancel _ _ _ _ _ _ q400 q5 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      have q402 := Oom.fuse_cancel _ _ _ _ _ _ q401 (Oom.L c.H) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q403 := Oom.fuse_both _ _ _ _ _ _ q402 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q404 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ 20 :)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                                      have q405 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20)
                                                      have q406 := Oom.fuse_right _ _ _ _ _ _ q405 q3 (Int.ofNat 20) (Int.negSucc 0) rfl
                                                      let q407 := Oom.L c.p
                                                      have q408 := Oom.fuse_left _ _ _ _ _ _ q406 q407 (Int.ofNat 20) (Int.ofNat 1) rfl
                                                      have q409 := Oom.fuse_cancel _ _ _ _ _ _ q408 q393 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q410 := Oom.fuse_both _ _ _ _ _ _ q409 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q411 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                                      have q412 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      let q413 := Oom.L (2 ^ c.dp)
                                                      have q414 := Oom.fuse_left _ _ _ _ _ _ q412 q413 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q415 := Oom.fuse_cancel _ _ _ _ _ _ q414 q407 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q417 := Oom.fuse_cancel _ _ _ _ _ _ q12 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q418 := Oom.fuse_cancel _ _ _ _ _ _ q417 q413 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q419 := Oom.fuse_both _ _ _ _ _ _ q418 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q420 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                                      have q421 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q413 (Oom.dot (Int.ofNat 1) q3 Oom.dotZ))) q420
                                                      have q422 := Oom.fuse_pos _ _ _ _ _ _ q419 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q421
                                                      have q423 := Oom.fuse_neg _ _ _ _ _ _ q416 rfl rfl rfl false false q422
                                                      have q424 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q407 (Oom.dot (Int.ofNat 1) q413 Oom.dotZ)))) _ q411 q423
                                                      have q425 := Oom.fuse_cancel _ _ _ _ _ _ q417 q407 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q426 := Oom.fuse_both _ _ _ _ _ _ q425 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q427 := Oom.fuse_pos _ _ _ _ _ _ q426 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q424)
                                                      have q428 := Oom.fuse_neg _ _ _ _ _ _ q410 rfl rfl rfl false false q427
                                                      have q429 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                      have q430 := Oom.fuse_cancel _ _ _ _ _ _ q429 q3 (Int.negSucc 19) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q431 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                      have q432 := Oom.fuse_both _ _ _ _ _ _ q430 Oom.dotU (Int.negSucc 0)
                                                        (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q431
                                                      have q433 := Oom.fuse_pos _ _ _ _ _ _ q432 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q283
                                                      have q434 := Oom.fuse_cancel _ _ _ _ _ _ q33 q393 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q435 := Oom.fuse_both _ _ _ _ _ _ q434 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q436 := Oom.fuse_neg _ _ _ _ _ _ q435 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q433
                                                      let q437 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q393 Oom.dotZ)
                                                      have q438 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q393 (Oom.dot (Int.ofNat 20) q407 Oom.dotZ))))
                                                        (Oom.Miss false q437) _ q404 q428 q436
                                                      have q439 := Oom.fuse_cancel _ _ _ _ _ _ q40 q393 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q440 := Oom.fuse_both _ _ _ _ _ _ q439 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q441 := Oom.fuse_pos _ _ _ _ _ _ q440 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q438)
                                                      let q443 := Oom.L (2 ^ c.dH)
                                                      have q445 := fun (q442 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) q443 Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                                                        (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q443 _ _ _ rfl) q442)
                                                      have q446 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.negSucc 9) (Int.ofNat 10) rfl
                                                      have q447 := Oom.fuse_left _ _ _ _ _ _ q446 q443 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q448 := Oom.fuse_cancel _ _ _ _ _ _ q447 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q449 := Oom.fuse_both _ _ _ _ _ _ q448 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q450 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH :))
                                                      have q453 := fun (q451 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q110 (Oom.dot (Int.negSucc 0) q126 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _
                                                        (Oom.eq_bwd _ _ (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q126 q110 _ _ rfl) q451)
                                                      have q454 := Oom.fuse_cancel _ _ _ _ _ _ q12 q5 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      have q455 := Oom.fuse_cancel _ _ _ _ _ _ q454 q126 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q456 := Oom.fuse_both _ _ _ _ _ _ q455 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q457 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                                      have q458 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q126 (Oom.dot (Int.negSucc 9) q5 Oom.dotZ))) q457
                                                      have q459 := Oom.fuse_pos _ _ _ _ _ _ q456 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q458
                                                      have q460 := Oom.fuse_left _ _ _ _ _ _ q446 q126 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q461 := Oom.fuse_cancel _ _ _ _ _ _ q460 q110 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q462 := Oom.fuse_both _ _ _ _ _ _ q461 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q463 := Oom.fuse_neg _ _ _ _ _ _ q462 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q459
                                                      have q464 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q453 q463)
                                                      have q465 := Oom.fuse_cancel _ _ _ _ _ _ q454 q110 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q467 := Oom.fuse_pos _ _ _ _ _ _ q466 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q464
                                                      have q468 := Oom.fuse_left _ _ _ _ _ _ q446 q110 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q469 := Oom.fuse_cancel _ _ _ _ _ _ q468 q443 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q470 := Oom.fuse_both _ _ _ _ _ _ q469 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q471 := Oom.fuse_neg _ _ _ _ _ _ q470 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q467
                                                      have q472 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q443 (Oom.dot (Int.negSucc 0) q110 Oom.dotZ)))) _ q450 q471
                                                      have q473 := Oom.fuse_cancel _ _ _ _ _ _ q454 q443 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q474 := Oom.fuse_both _ _ _ _ _ _ q473 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q475 := Oom.fuse_pos _ _ _ _ _ _ q474 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q472)
                                                      have q476 := Oom.fuse_neg _ _ _ _ _ _ q449 rfl rfl rfl false false q475
                                                      have q477 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q445 q476)
                                                      have q478 := Oom.fuse_pos _ _ _ _ _ _ q403 rfl rfl rfl true _ q441 q477
                                                      have q479 := Oom.fuse_neg _ _ _ _ _ _ q398 rfl rfl rfl false false q478
                                                      have q480 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ 20 :)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                                      have q481 := Oom.fuse_right _ _ _ _ _ _ q405 q3 (Int.negSucc 19) (Int.ofNat 1) rfl
                                                      have q482 := Oom.fuse_left _ _ _ _ _ _ q481 q407 (Int.negSucc 19) (Int.negSucc 0) rfl
                                                      have q483 := Oom.fuse_cancel _ _ _ _ _ _ q482 q393 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q484 := Oom.fuse_both _ _ _ _ _ _ q483 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q487 := fun (q485 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q407 (Oom.dot (Int.negSucc 0) q413 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                        (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q413 q407 _ _ rfl) q485)
                                                      have q488 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q489 := Oom.fuse_left _ _ _ _ _ _ q488 q413 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q490 := Oom.fuse_cancel _ _ _ _ _ _ q489 q407 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                      have q491 := Oom.fuse_both _ _ _ _ _ _ q490 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q492 := Oom.fuse_cancel _ _ _ _ _ _ q12 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                      have q493 := Oom.fuse_cancel _ _ _ _ _ _ q492 q413 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q494 := Oom.fuse_both _ _ _ _ _ _ q493 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q495 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                                      have q496 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q413 (Oom.dot (Int.negSucc 0) q3 Oom.dotZ))) q495
                                                      have q497 := Oom.fuse_pos _ _ _ _ _ _ q494 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q496
                                                      have q498 := Oom.fuse_neg _ _ _ _ _ _ q491 rfl rfl rfl false false q497
                                                      have q499 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q487 q498)
                                                      have q500 := Oom.fuse_cancel _ _ _ _ _ _ q492 q407 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q501 := Oom.fuse_both _ _ _ _ _ _ q500 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                      have q502 := Oom.fuse_pos _ _ _ _ _ _ q501 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q499
                                                      have q503 := Oom.fuse_neg _ _ _ _ _ _ q484 rfl rfl rfl false false q502
                                                      have q504 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q393 (Oom.dot (Int.negSucc 19) q407 Oom.dotZ)))) _ q480 q503
                                                      have q505 := Oom.fuse_right _ _ _ _ _ _ q12 q3 (Int.negSucc 19) (Int.negSucc 19) rfl
                                                      have q506 := Oom.fuse_cancel _ _ _ _ _ _ q505 q393 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q507 := Oom.fuse_both _ _ _ _ _ _ q506 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                      have q508 := Oom.fuse_pos _ _ _ _ _ _ q432 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q283
                                                      have q509 := Oom.fuse_pos _ _ _ _ _ _ q507 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q508 (Oom.FM.Forward.toHolds _ _ q504)
                                                      have q510 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q386 (Oom.dot (Int.negSucc 9) q5 (Oom.dot
                                                        (Int.ofNat 20) q3 Oom.dotZ))))) _ q509
                                                      have q511 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q386 (Oom.dot (Int.negSucc 0) (Oom.L c.H) (Oom.dot
                                                        (Int.ofNat 1) q393 Oom.dotZ))))) (Oom.Miss false q437) _ q392 q479 q510
                                                      have q512 := Oom.fuse_cancel _ _ _ _ _ _ q40 q5 (Int.ofNat 10) (Int.negSucc 9) rfl
                                                      have q513 := Oom.fuse_cancel _ _ _ _ _ _ q512 q386 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q514 := Oom.fuse_both _ _ _ _ _ _ q513 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q515 := Oom.fuse_pos _ _ _ _ _ _ q514 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q511)
                                                      have q516 := Oom.fuse_left _ _ _ _ _ _ q381 q386 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                      have q517 := Oom.fuse_cancel _ _ _ _ _ _ q516 (Oom.L c.q) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q518 := Oom.fuse_both _ _ _ _ _ _ q517 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q519 := Oom.fuse_neg _ _ _ _ _ _ q518 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q515
                                                      have q520 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q388 q519)
                                                      have q521 := Oom.fuse_cancel _ _ _ _ _ _ q512 (Oom.L c.q) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                      have q522 := Oom.fuse_both _ _ _ _ _ _ q521 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                      have q523 := Oom.fuse_pos _ _ _ _ _ _ q522 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q520
                                                      have q524 := Oom.fuse_neg _ _ _ _ _ _ q384 rfl rfl rfl true true q523
                                                      have q528 := fun (q1 : Nat.lt c.q (Nat.card (Vec f.n × Vec (lo c)))) => have q380 := (fun (q378 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot
                                                        (Int.negSucc 0) (Oom.L c.q) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q9 _ _ rfl) q378) :);
                                                        have q525 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q380 q524) :); have q526 := (Oom.fuse_pos _ _ _ _ _ _ q377 rfl rfl rfl false _ q288 q525 :);
                                                        (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q9 (Oom.dot (Int.ofNat 1) q7 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                                                           (@Nat.card_prod _ _))) q372 q526 :)
                                                      exact Nat.le_of_not_gt q528))
  exact ⟨p, h _⟩

end OAI.NumberTheory.HeckeWeil.Flats.Press.Index.Panel
