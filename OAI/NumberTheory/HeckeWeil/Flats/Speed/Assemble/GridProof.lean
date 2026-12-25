-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.GridCalc
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.GridView

/-!
# Pricing a spliced grid
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

namespace Splice
-- large instance terms with `Hidden`
set_option synthInstance.maxSize 512

variable {c : Scale} {s : Stage c}

/-- Segment allowance for one line (both terminal checks and hiding) -/
def net (s : Stage c) : ℝ :=
  (2 * s.L + 2 * slack s - (radius s : ℝ)) * s.src.B

/-- Cancellation and absorption: cell base includes catalyst credit;
the sum of line allowances includes minus this credit summed over cells. -/
lemma net_sufficient (s : Stage c) :
    (∑ _ : Line s, net s) + ↑(Nat.card s.Pos * s.cellBase) ≤ (s.gridBase : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_prod, Nat.card_fin, s.card_pos, nsmul_eq_mul]
  let cost := (2 * c.k * (s.cells * s.src.B)) * s.L +
    (256 * radixExtra * (s.cells * s.src.volume) +
     2 * slack s * s.cells * c.k * s.src.B)
  have h : cost ≤ s.gridBase := by
    exact Nat.add_le_add le_rfl (by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := s.cells * Level.volume s.src
                                     let q3 := 512 * radixExtra * q2
                                     let q4 := 256 * radixExtra * q2
                                     let q5 := 2 * slack s
                                     let q6 := q5 * s.cells * c.k
                                     let q7 := Level.B s.src
                                     let q8 := q6 * q7
                                     let q9 := q4 + q8
                                     let q11 := Oom.V s.cellsBits
                                     let q12 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 Oom.dotZ)
                                     let q14 := Oom.dot (Int.negSucc 0) q11 Oom.dotZ
                                     have q17 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 139999999999999999999999999999999999999999999999999999999999999999999999999000000000000000029)
                                     have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q19 := @Eq.refl ℤ (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999000000000000000028)
                                     have q20 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999000000000000000028) (Int.ofNat 0) (Int.negSucc 0) q19
                                     have q24 := fun (q10 : Oom.Miss false q12 → False) (q13 : Oom.Miss true (Oom.dot
                                       (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999000000000000000028) Oom.dotU q14) → False) => have q22 := (fun (q16 : Oom.Holds false q12) =>
                                       have q21 := (Oom.fuse_pos _ _ _ _ _ _ q20 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q16 :); (q13 q21 :) :);
                                       (Oom.pivot _ _ (fun (q15 : Oom.Miss false q12) => q10 q15) q22 :)
                                     let q26 := Oom.V c.M
                                     let q27 := Oom.dot (Int.ofNat 1) q26 Oom.dotZ
                                     let q28 := Oom.dot (Int.negSucc 999999999999999999) Oom.dotU q27
                                     let q30 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 37037037037037037037037037037037036) q26 Oom.dotZ)
                                     have q34 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000136000000000000000000000000000000000000000000000000000000000000000000000000)
                                       (Int.ofNat 1)
                                     have q35 := Oom.fuse_left _ _ _ _ _ _ q34 q11 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 q26
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000135999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q37 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000136000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028)
                                     have q38 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.negSucc 28) (Int.negSucc 999999999999999999)
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000136000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028) q37
                                     have q41 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 140000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                     have q42 := Oom.fuse_left _ _ _ _ _ _ q41 q11 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q43 := Oom.fuse_cancel _ _ _ _ _ _ q42 q26 (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q44 := @Eq.refl ℤ (Int.negSucc 140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028)
                                     have q45 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.negSucc 28) (Int.negSucc 999999999999999999)
                                       (Int.negSucc 140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028) q44
                                     have q48 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 139999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                                     have q49 := Oom.fuse_left _ _ _ _ _ _ q48 q11 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q26 (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.negSucc 28) (Int.negSucc 999999999999999999)
                                       (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999000000000000000028) q19
                                     have q53 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 139999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 139999999999999999999999999999999999999999999999999999999999999999999999999000000000000000028)
                                     have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 q26 (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q55 := @Eq.refl ℤ (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999000000000000000027)
                                     have q56 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.negSucc 27) (Int.negSucc 999999999999999999) (Int.negSucc 0) q55
                                     have q58 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 37037037037037037037037037037037037) (Int.ofNat 37037037037037037037037037037037037000000000000000001)
                                     have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 q26 (Int.negSucc 37037037037037037037037037037037036) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q60 := @Eq.refl ℤ (Int.negSucc 37037037037037037037037037037037037000000000000000000)
                                     have q61 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q60
                                     have q65 := fun (q25 : Oom.Miss false q28 → False) (q29 : Oom.Miss true (Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000135999999999999999999999999999999999999999999999999999999999999999999999999) q26 q14)) → Oom.Miss true (Oom.dot
                                       (Int.negSucc 28) Oom.dotU (Oom.dot (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999) q26 q14)) → Oom.Miss true (Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot
                                       (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999998) q26 q14)) → Oom.Miss true (Oom.dot (Int.negSucc 27) Oom.dotU (Oom.dot
                                       (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999998) q26 Oom.dotZ)) → Oom.Miss true q30 → False) (q31 : Oom.Miss true (Oom.dot
                                       (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999000000000000000028) Oom.dotU q14)) => have q39 := (Oom.weaken true true
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000136000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028)
                                       (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999000000000000000028) q14 rfl q31 :); have q46 := (Oom.weaken true true
                                       (Int.negSucc 140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028)
                                       (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999000000000000000028) q14 rfl q31 :); have q63 := (fun (q33 : Oom.Holds false q28) =>
                                       have q40 := (Oom.fuse_pos _ _ _ _ _ _ q38 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q39 q33 :); have q47 := (Oom.fuse_pos _ _ _ _ _ _ q45 (@Eq.refl Bool true)
                                       (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q46 q33 :); have q52 := (Oom.fuse_pos _ _ _ _ _ _ q51 rfl rfl rfl true _ q31 q33 :); have q57 := (Oom.fuse_pos _ _ _ _ _ _ q56 (@Eq.refl Bool true)
                                       (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q33 :); have q62 := (Oom.fuse_pos _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                       (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q33 :); (q29 q40 q47 q52 q57 q62 :) :); (Oom.pivot _ _ (fun (q32 : Oom.Miss false q28) => q25 q32) q63 :)
                                     have q68 := fun (q66 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q26 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                       (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q26 _ _ rfl) q66)
                                     have q69 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                     have q70 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q71 := Oom.fuse_cancel _ _ _ _ _ _ q70 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                     have q73 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                     have q74 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q73)
                                     have q75 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                     have q76 := Oom.fuse_cancel _ _ _ _ _ _ q75 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                     have q78 := Oom.fuse_pos _ _ _ _ _ _ q77 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q74
                                     have q79 := Oom.fuse_neg _ _ _ _ _ _ q72 rfl rfl rfl false false q78
                                     let q81 := Oom.V c.S
                                     let q82 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q81 (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q26 Oom.dotZ))
                                     let q84 := Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot (Int.negSucc 139) q81 q14)
                                     let q85 := Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot (Int.negSucc 139) q81 (Oom.dot (Int.ofNat 1) q26 q14))
                                     let q86 := Oom.dot (Int.negSucc 139) q81 q27
                                     let q87 := Oom.dot (Int.negSucc 27) Oom.dotU q86
                                     have q95 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000136) (Int.ofNat 1)
                                     have q96 := Oom.fuse_left _ _ _ _ _ _ q95 q11 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q97 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000135999999999999999999999999999999999999999999999999999999999999999999999999)
                                     have q98 := Oom.fuse_right _ _ _ _ _ _ q96 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000135999999999999999999999999999999999999999999999999999999999999999999999999) q97
                                     have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 q81 (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000135) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.negSucc 28) (Int.ofNat 0) (Int.negSucc 28) rfl
                                     have q102 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 140) (Int.ofNat 1)
                                     have q103 := Oom.fuse_left _ _ _ _ _ _ q102 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q104 := Oom.fuse_right _ _ _ _ _ _ q103 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                     have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 q81 (Int.negSucc 139) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.negSucc 28) (Int.ofNat 0) (Int.negSucc 28) rfl
                                     have q108 := Oom.fuse_both _ _ _ _ _ _ q103 q26 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999998) rfl
                                     have q109 := Oom.fuse_cancel _ _ _ _ _ _ q108 q81 (Int.negSucc 139) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.negSucc 28) (Int.ofNat 0) (Int.negSucc 28) (@Eq.refl ℤ (Int.negSucc 28))
                                     have q112 := Oom.fuse_both _ _ _ _ _ _ q102 q26 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999998) rfl
                                     have q113 := Oom.fuse_cancel _ _ _ _ _ _ q112 q81 (Int.negSucc 139) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.negSucc 27) (Int.ofNat 0) (Int.negSucc 27) (@Eq.refl ℤ (Int.negSucc 27))
                                     have q118 := fun (q80 : Oom.Miss false q82 → False) (q83 : Oom.Miss true (Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000135) q81 q14)) → Oom.Miss true q84 → Oom.Miss true q85 → Oom.Miss true q87 → Oom.Miss true q30 → False)
                                       (q88 : Oom.Miss true (Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000135999999999999999999999999999999999999999999999999999999999999999999999999) q26 q14))) (q89 : Oom.Miss true (Oom.dot
                                       (Int.negSucc 28) Oom.dotU (Oom.dot (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999999) q26 q14))) (q90 : Oom.Miss true (Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot
                                       (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999998) q26 q14))) (q91 : Oom.Miss true (Oom.dot (Int.negSucc 27) Oom.dotU (Oom.dot
                                       (Int.negSucc 139999999999999999999999999999999999999999999999999999999999999999999999998) q26 Oom.dotZ))) (q92 : Oom.Miss true q30) => have q116 := (fun (q94 : Oom.Holds false q82) =>
                                       have q101 := (Oom.fuse_pos _ _ _ _ _ _ q100 rfl rfl rfl true _ q88 q94 :); have q107 := (Oom.fuse_pos _ _ _ _ _ _ q106 rfl rfl rfl true _ q89 q94 :); have q111 := (Oom.fuse_pos _ _ _ _ _ _ q110
                                       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q90 q94 :); have q115 := (Oom.fuse_pos _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                       (@Eq.refl Bool true) true _ q91 q94 :); (q83 q101 q107 q111 q115 q92 :) :); (Oom.pivot _ _ (fun (q93 : Oom.Miss false q82) => q80 q93) q116 :)
                                     let q120 := Oom.V (shield 1000000000000000000 * c.dS)
                                     have q122 := fun (q119 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q81 (Oom.dot (Int.negSucc 0) q120 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q120 q81 _ _ rfl) q119)
                                     have q123 := Oom.fuse_right _ _ _ _ _ _ q69 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                     have q124 := Oom.fuse_left _ _ _ _ _ _ q123 q120 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q125 := Oom.fuse_cancel _ _ _ _ _ _ q124 q81 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q126 := Oom.fuse_both _ _ _ _ _ _ q125 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q127 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                     have q128 := Oom.fuse_right _ _ _ _ _ _ q127 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                     have q129 := Oom.fuse_left _ _ _ _ _ _ q128 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                     have q130 := Oom.fuse_cancel _ _ _ _ _ _ q129 q120 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     let q133 := Oom.V (shield 1000000000000000000 * c.R)
                                     have q135 := fun (q132 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q133 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q133 _ _ _ rfl) q132)
                                     have q136 := Oom.fuse_right _ _ _ _ _ _ q69 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                     have q137 := Oom.fuse_left _ _ _ _ _ _ q136 q133 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q140 := Oom.fuse_right _ _ _ _ _ _ q127 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                     have q141 := Oom.fuse_left _ _ _ _ _ _ q140 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                     have q142 := Oom.fuse_cancel _ _ _ _ _ _ q141 q133 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     let q145 := Oom.V (shield 1000000000000000000 * c.R0)
                                     have q147 := fun (q144 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q145 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q145 _ _ _ rfl) q144)
                                     have q148 := Oom.fuse_right _ _ _ _ _ _ q69 q26 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                     have q149 := Oom.fuse_left _ _ _ _ _ _ q148 q145 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q150 := Oom.fuse_cancel _ _ _ _ _ _ q149 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q152 := Oom.fuse_right _ _ _ _ _ _ q127 q26 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                     have q153 := Oom.fuse_left _ _ _ _ _ _ q152 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                     have q154 := Oom.fuse_cancel _ _ _ _ _ _ q153 q145 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q158 := fun (q156 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.M)) Oom.dotZ)))) =>
                                       Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q156)
                                     have q159 := Oom.fuse_right _ _ _ _ _ _ q69 q26 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                     have q160 := Oom.fuse_left _ _ _ _ _ _ q159 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q161 := Oom.fuse_cancel _ _ _ _ _ _ q160 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q162 := Oom.fuse_both _ _ _ _ _ _ q161 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q163 := Oom.fuse_cancel _ _ _ _ _ _ q75 q26 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                     have q164 := Oom.fuse_cancel _ _ _ _ _ _ q163 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q166 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.M)) (Oom.dot (Int.negSucc 999999999999999999) q26 Oom.dotZ)))
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                     have q167 := Oom.fuse_pos _ _ _ _ _ _ q165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q166
                                     have q168 := Oom.fuse_neg _ _ _ _ _ _ q162 rfl rfl rfl false false q167
                                     have q169 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q158 q168)
                                     have q170 := Oom.fuse_cancel _ _ _ _ _ _ q163 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q172 := Oom.fuse_pos _ _ _ _ _ _ q171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q169
                                     have q173 := Oom.fuse_neg _ _ _ _ _ _ q155 rfl rfl rfl false false q172
                                     have q174 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q145 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q173
                                     have q175 := Oom.fuse_cancel _ _ _ _ _ _ q75 q26 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                     have q176 := Oom.fuse_cancel _ _ _ _ _ _ q175 q145 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q178 := Oom.fuse_pos _ _ _ _ _ _ q177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q174)
                                     have q179 := Oom.fuse_neg _ _ _ _ _ _ q151 rfl rfl rfl false false q178
                                     have q180 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q147 q179)
                                     have q181 := Oom.fuse_cancel _ _ _ _ _ _ q175 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q183 := Oom.fuse_pos _ _ _ _ _ _ q182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q180
                                     have q184 := Oom.fuse_neg _ _ _ _ _ _ q143 rfl rfl rfl false false q183
                                     have q185 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q133 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q184
                                     have q186 := Oom.fuse_cancel _ _ _ _ _ _ q75 q26 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                     have q187 := Oom.fuse_cancel _ _ _ _ _ _ q186 q133 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q189 := Oom.fuse_pos _ _ _ _ _ _ q188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q185)
                                     have q190 := Oom.fuse_neg _ _ _ _ _ _ q139 rfl rfl rfl false false q189
                                     have q191 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q135 q190)
                                     have q192 := Oom.fuse_cancel _ _ _ _ _ _ q186 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q194 := Oom.fuse_pos _ _ _ _ _ _ q193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q191
                                     have q195 := Oom.fuse_neg _ _ _ _ _ _ q131 rfl rfl rfl false false q194
                                     have q196 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q120 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q195
                                     have q197 := Oom.fuse_cancel _ _ _ _ _ _ q75 q26 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                     have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 q120 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q200 := Oom.fuse_pos _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q196)
                                     have q201 := Oom.fuse_neg _ _ _ _ _ _ q126 rfl rfl rfl false false q200
                                     let q203 := Oom.V c.dp
                                     let q204 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q203 (Oom.dot (Int.negSucc 999999999999999999) q81 Oom.dotZ))
                                     let q206 := Oom.dot (Int.negSucc 135) q81 q14
                                     have q214 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                                     have q215 := Oom.fuse_left _ _ _ _ _ _ q214 q11 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q216 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000135)
                                     have q217 := Oom.fuse_both _ _ _ _ _ _ q215 q81 (Int.negSucc 135) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000135) q216
                                     have q218 := Oom.fuse_cancel _ _ _ _ _ _ q217 q203 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.negSucc 28) (Int.ofNat 0) (Int.negSucc 28) rfl
                                     have q223 := fun (q202 : Oom.Miss false q204 → False) (q205 : Oom.Miss true (Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q203 q206)) → Oom.Miss true q84 → Oom.Miss true q85 → Oom.Miss true q87 → Oom.Miss true q30 → False) (q207 : Oom.Miss true (Oom.dot
                                       (Int.negSucc 28) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000135) q81 q14))) (q208 : Oom.Miss true q84) (q209 : Oom.Miss true q85)
                                       (q210 : Oom.Miss true q87) (q211 : Oom.Miss true q30) => have q221 := (fun (q213 : Oom.Holds false q204) => have q220 := (Oom.fuse_pos _ _ _ _ _ _ q219 rfl rfl rfl true _ q207 q213 :);
                                       (q205 q220 q208 q209 q210 q211 :) :); (Oom.pivot _ _ (fun (q212 : Oom.Miss false q204) => q202 q212) q221 :)
                                     have q226 := fun (q224 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q203 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                       (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q203 _ _ rfl) q224)
                                     have q227 := Oom.fuse_right _ _ _ _ _ _ q69 q81 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                     have q228 := Oom.fuse_left _ _ _ _ _ _ q227 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q229 := Oom.fuse_cancel _ _ _ _ _ _ q228 q203 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q230 := Oom.fuse_both _ _ _ _ _ _ q229 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q231 := Oom.fuse_cancel _ _ _ _ _ _ q75 q81 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                     have q232 := Oom.fuse_cancel _ _ _ _ _ _ q231 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q234 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q81 Oom.dotZ)))
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                     have q235 := Oom.fuse_pos _ _ _ _ _ _ q233 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q234
                                     have q236 := Oom.fuse_neg _ _ _ _ _ _ q230 rfl rfl rfl false false q235
                                     let q238 := Oom.V c.dT
                                     let q239 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q238 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q203 Oom.dotZ))
                                     have q248 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                                     have q249 := Oom.fuse_left _ _ _ _ _ _ q248 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q250 := Oom.fuse_left _ _ _ _ _ _ q249 q81 (Int.negSucc 135) (Int.negSucc 135) rfl
                                     have q251 := Oom.fuse_both _ _ _ _ _ _ q250 q203 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                     have q252 := Oom.fuse_cancel _ _ _ _ _ _ q251 q238 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
                                     have q253 := Oom.fuse_both _ _ _ _ _ _ q252 Oom.dotU (Int.negSucc 28) (Int.ofNat 0) (Int.negSucc 28) rfl
                                     have q257 := fun (q237 : Oom.Miss false q239 → False) (q240 : Oom.Miss true (Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999) q238 (Oom.dot
                                       (Int.negSucc 9999) q203 q206))) → Oom.Miss true q84 → Oom.Miss true q85 → Oom.Miss true q87 → Oom.Miss true q30 → False) (q241 : Oom.Miss true (Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000009999) q203 q206))) (q242 : Oom.Miss true q84) (q243 : Oom.Miss true q85) (q244 : Oom.Miss true q87) (q245 : Oom.Miss true q30) =>
                                       have q255 := (fun (q247 : Oom.Holds false q239) => have q254 := (Oom.fuse_pos _ _ _ _ _ _ q253 rfl rfl rfl true _ q241 q247 :); (q240 q254 q242 q243 q244 q245 :) :);
                                       (Oom.pivot _ _ (fun (q246 : Oom.Miss false q239) => q237 q246) q255 :)
                                     let q259 := Oom.V (shield 1000000000000000000 * c.dJ)
                                     have q261 := fun (q258 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q238 (Oom.dot (Int.negSucc 0) q259 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c)
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q259 q238 _ _ rfl) q258)
                                     have q262 := Oom.fuse_right _ _ _ _ _ _ q69 q203 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                     have q263 := Oom.fuse_left _ _ _ _ _ _ q262 q259 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q264 := Oom.fuse_cancel _ _ _ _ _ _ q263 q238 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q266 := Oom.fuse_right _ _ _ _ _ _ q127 q203 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                     have q267 := Oom.fuse_left _ _ _ _ _ _ q266 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                     have q268 := Oom.fuse_cancel _ _ _ _ _ _ q267 q259 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q269 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q272 := fun (q270 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) =>
                                       Oom.Laws.V_le _ _ (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q270)
                                     have q273 := Oom.fuse_right _ _ _ _ _ _ q69 q203 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                     have q274 := Oom.fuse_left _ _ _ _ _ _ q273 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q275 := Oom.fuse_cancel _ _ _ _ _ _ q274 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q277 := Oom.fuse_cancel _ _ _ _ _ _ q75 q203 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                     have q278 := Oom.fuse_cancel _ _ _ _ _ _ q277 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q280 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q203 Oom.dotZ)))
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                     have q281 := Oom.fuse_pos _ _ _ _ _ _ q279 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q280
                                     have q282 := Oom.fuse_neg _ _ _ _ _ _ q276 rfl rfl rfl false false q281
                                     have q283 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q272 q282)
                                     have q284 := Oom.fuse_cancel _ _ _ _ _ _ q277 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q285 := Oom.fuse_both _ _ _ _ _ _ q284 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q286 := Oom.fuse_pos _ _ _ _ _ _ q285 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q283
                                     have q287 := Oom.fuse_neg _ _ _ _ _ _ q269 rfl rfl rfl false false q286
                                     have q288 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q259 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q287
                                     have q289 := Oom.fuse_cancel _ _ _ _ _ _ q75 q203 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                     have q290 := Oom.fuse_cancel _ _ _ _ _ _ q289 q259 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q291 := Oom.fuse_both _ _ _ _ _ _ q290 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q292 := Oom.fuse_pos _ _ _ _ _ _ q291 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q288)
                                     have q293 := Oom.fuse_neg _ _ _ _ _ _ q265 rfl rfl rfl false false q292
                                     let q295 := Oom.L s.cells
                                     let q296 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q295 q14)
                                     let q298 := Oom.dot (Int.negSucc 139) q81 Oom.dotZ
                                     have q306 := Oom.fuse_right _ _ _ _ _ _ q75 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q307 := Oom.fuse_left _ _ _ _ _ _ q306 q81 (Int.negSucc 135) (Int.negSucc 135) rfl
                                     have q308 := Oom.fuse_left _ _ _ _ _ _ q307 q203 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                     have q309 := Oom.fuse_left _ _ _ _ _ _ q308 q238 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                     have q310 := Oom.fuse_cancel _ _ _ _ _ _ q309 q295 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q311 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.negSucc 28) (Int.ofNat 0) (Int.negSucc 28) rfl
                                     have q313 := Oom.fuse_left _ _ _ _ _ _ q306 q81 (Int.negSucc 139) (Int.negSucc 139) rfl
                                     have q314 := Oom.fuse_cancel _ _ _ _ _ _ q313 q295 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q315 := Oom.fuse_both _ _ _ _ _ _ q314 Oom.dotU (Int.negSucc 28) (Int.ofNat 0) (Int.negSucc 28) (@Eq.refl ℤ (Int.negSucc 28))
                                     have q317 := Oom.fuse_left _ _ _ _ _ _ q306 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q318 := Oom.fuse_left _ _ _ _ _ _ q317 q81 (Int.negSucc 139) (Int.negSucc 139) rfl
                                     have q319 := Oom.fuse_cancel _ _ _ _ _ _ q318 q295 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.negSucc 28) (Int.ofNat 0) (Int.negSucc 28) (@Eq.refl ℤ (Int.negSucc 28))
                                     have q324 := fun (q294 : Oom.Miss false q296 → False) (q297 : Oom.Miss true (Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot (Int.negSucc 0) q295 (Oom.dot (Int.negSucc 999999999999999999) q238 (Oom.dot
                                       (Int.negSucc 9999) q203 (Oom.dot (Int.negSucc 135) q81 Oom.dotZ))))) → Oom.Miss true (Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot (Int.negSucc 0) q295 q298)) → Oom.Miss true (Oom.dot
                                       (Int.negSucc 28) Oom.dotU (Oom.dot (Int.negSucc 0) q295 q86)) → Oom.Miss true q87 → Oom.Miss true q30 → False) (q299 : Oom.Miss true (Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot
                                       (Int.negSucc 999999999999999999) q238 (Oom.dot (Int.negSucc 9999) q203 q206)))) (q300 : Oom.Miss true q84) (q301 : Oom.Miss true q85) (q302 : Oom.Miss true q87) (q303 : Oom.Miss true q30) =>
                                       have q322 := (fun (q305 : Oom.Holds false q296) => have q312 := (Oom.fuse_pos _ _ _ _ _ _ q311 rfl rfl rfl true _ q299 q305 :); have q316 := (Oom.fuse_pos _ _ _ _ _ _ q315 (@Eq.refl Bool true)
                                       (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q300 q305 :); have q321 := (Oom.fuse_pos _ _ _ _ _ _ q320 rfl rfl rfl true _ q301 q305 :); (q297 q312 q316 q321 q302 q303 :) :);
                                       (Oom.pivot _ _ (fun (q304 : Oom.Miss false q296) => q294 q304) q322 :)
                                     have q326 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Stage.cells_pow c s))
                                     have q328 := fun (q325 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q295 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ s.cellsBits)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ q326
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q295 _ _ rfl) q325)
                                     have q329 := Oom.fuse_right _ _ _ _ _ _ q69 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q330 := Oom.fuse_left _ _ _ _ _ _ q329 (Oom.L (2 ^ s.cellsBits) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q331 := Oom.fuse_cancel _ _ _ _ _ _ q330 q295 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q333 := Oom.fuse_cancel _ _ _ _ _ _ q75 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q334 := Oom.fuse_cancel _ _ _ _ _ _ q333 (Oom.L (2 ^ s.cellsBits) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q335 := Oom.fuse_both _ _ _ _ _ _ q334 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q336 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ s.cellsBits :))
                                     have q337 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ s.cellsBits)) q14) :) q336
                                     have q338 := Oom.fuse_pos _ _ _ _ _ _ q335 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q337
                                     have q339 := Oom.fuse_neg _ _ _ _ _ _ q332 rfl rfl rfl false false q338
                                     let q341 := Oom.V s.src.GBits
                                     let q342 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q341 q298)
                                     let q344 := Oom.dot (Int.negSucc 9999) q203 (Oom.dot (Int.ofNat 4) q81 Oom.dotZ)
                                     let q345 := Oom.dot (Int.negSucc 0) q341 (Oom.dot (Int.negSucc 0) q295 (Oom.dot (Int.negSucc 999999999999999999) q238 q344))
                                     let q346 := Oom.dot (Int.negSucc 28) Oom.dotU q345
                                     let q347 := Oom.dot (Int.negSucc 0) q295 Oom.dotZ
                                     let q348 := Oom.dot (Int.negSucc 0) q341 q347
                                     let q349 := Oom.dot (Int.negSucc 28) Oom.dotU q348
                                     let q350 := Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot (Int.negSucc 0) q341 (Oom.dot (Int.negSucc 0) q295 q27))
                                     let q351 := Oom.dot (Int.negSucc 27) Oom.dotU (Oom.dot (Int.negSucc 0) q341 q27)
                                     have q359 := Oom.fuse_both _ _ _ _ _ _ q75 q81 (Int.ofNat 4) (Int.negSucc 139) (Int.negSucc 135) rfl
                                     have q360 := Oom.fuse_left _ _ _ _ _ _ q359 q203 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                     have q361 := Oom.fuse_left _ _ _ _ _ _ q360 q238 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                     have q362 := Oom.fuse_left _ _ _ _ _ _ q361 q295 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.negSucc 28) (Int.ofNat 0) (Int.negSucc 28) rfl
                                     have q366 := Oom.fuse_right _ _ _ _ _ _ q75 q81 (Int.negSucc 139) (Int.negSucc 139) rfl
                                     have q367 := Oom.fuse_left _ _ _ _ _ _ q366 q295 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q368 := Oom.fuse_cancel _ _ _ _ _ _ q367 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q369 := Oom.fuse_both _ _ _ _ _ _ q368 Oom.dotU (Int.negSucc 28) (Int.ofNat 0) (Int.negSucc 28) (@Eq.refl ℤ (Int.negSucc 28))
                                     have q371 := Oom.fuse_left _ _ _ _ _ _ q75 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q372 := Oom.fuse_right _ _ _ _ _ _ q371 q81 (Int.negSucc 139) (Int.negSucc 139) rfl
                                     have q373 := Oom.fuse_left _ _ _ _ _ _ q372 q295 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q374 := Oom.fuse_cancel _ _ _ _ _ _ q373 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q375 := Oom.fuse_both _ _ _ _ _ _ q374 Oom.dotU (Int.negSucc 28) (Int.ofNat 0) (Int.negSucc 28) rfl
                                     have q377 := Oom.fuse_cancel _ _ _ _ _ _ q372 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q378 := Oom.fuse_both _ _ _ _ _ _ q377 Oom.dotU (Int.negSucc 27) (Int.ofNat 0) (Int.negSucc 27) rfl
                                     have q382 := fun (q340 : Oom.Miss false q342 → False) (q343 : Oom.Miss true q346 → Oom.Miss true q349 → Oom.Miss true q350 → Oom.Miss true q351 → Oom.Miss true q30 → False) (q352 : Oom.Miss true (Oom.dot
                                       (Int.negSucc 28) Oom.dotU (Oom.dot (Int.negSucc 0) q295 (Oom.dot (Int.negSucc 999999999999999999) q238 (Oom.dot (Int.negSucc 9999) q203 (Oom.dot (Int.negSucc 135) q81 Oom.dotZ))))))
                                       (q353 : Oom.Miss true (Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot (Int.negSucc 0) q295 q298))) (q354 : Oom.Miss true (Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot (Int.negSucc 0) q295 q86)))
                                       (q355 : Oom.Miss true q87) (q356 : Oom.Miss true q30) => have q380 := (fun (q358 : Oom.Holds false q342) => have q365 := (Oom.fuse_pos _ _ _ _ _ _ q364 rfl rfl rfl true _ q352 q358 :);
                                       have q370 := (Oom.fuse_pos _ _ _ _ _ _ q369 rfl rfl rfl true _ q353 q358 :); have q376 := (Oom.fuse_pos _ _ _ _ _ _ q375 rfl rfl rfl true _ q354 q358 :); have q379 := (Oom.fuse_pos _ _ _ _ _ _ q378
                                       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q355 q358 :); (q343 q365 q370 q376 q379 q356 :) :); (Oom.pivot _ _ (fun (q357 : Oom.Miss false q342) => q340 q357) q380 :)
                                     let q384 := Oom.L (c.s ^ shield 140)
                                     let q385 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q384 q298)
                                     have q390 := Oom.fuse_left _ _ _ _ _ _ q366 q341 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q391 := Oom.fuse_cancel _ _ _ _ _ _ q390 q384 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q392 := Oom.fuse_both _ _ _ _ _ _ q391 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q396 := fun (q383 : Oom.Miss false q385 → False) (q386 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q384 (Oom.dot (Int.ofNat 1) q341 Oom.dotZ))) → False)
                                       (q387 : Oom.Miss false q342) => have q394 := (fun (q389 : Oom.Holds false q385) => have q393 := (Oom.fuse_pos _ _ _ _ _ _ q392 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                       (@Eq.refl Bool true) false _ q387 q389 :); (q386 q393 :) :); (Oom.pivot _ _ (fun (q388 : Oom.Miss false q385) => q383 q388) q394 :)
                                     have q397 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ shield 140 :)) _ (shield_eq 140) (@Eq.refl Bool true)
                                     have q398 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 140)
                                     have q399 := Oom.fuse_right _ _ _ _ _ _ q398 q81 (Int.negSucc 139) (Int.ofNat 1) rfl
                                     let q400 := Oom.L c.s
                                     have q401 := Oom.fuse_left _ _ _ _ _ _ q399 q400 (Int.negSucc 139) (Int.negSucc 0) rfl
                                     have q402 := Oom.fuse_cancel _ _ _ _ _ _ q401 q384 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q403 := Oom.fuse_both _ _ _ _ _ _ q402 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q406 := fun (q404 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q400 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                       (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q400 _ _ rfl) q404)
                                     have q407 := Oom.fuse_right _ _ _ _ _ _ q69 q81 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q408 := Oom.fuse_left _ _ _ _ _ _ q407 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q409 := Oom.fuse_cancel _ _ _ _ _ _ q408 q400 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q410 := Oom.fuse_both _ _ _ _ _ _ q409 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q411 := Oom.fuse_cancel _ _ _ _ _ _ q75 q81 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q412 := Oom.fuse_cancel _ _ _ _ _ _ q411 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q413 := Oom.fuse_both _ _ _ _ _ _ q412 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q414 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
                                     have q415 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) q81 Oom.dotZ)) :) q414
                                     have q416 := Oom.fuse_pos _ _ _ _ _ _ q413 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q415
                                     have q417 := Oom.fuse_neg _ _ _ _ _ _ q410 rfl rfl rfl false false q416
                                     have q418 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q406 q417)
                                     have q419 := Oom.fuse_cancel _ _ _ _ _ _ q411 q400 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q421 := Oom.fuse_pos _ _ _ _ _ _ q420 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q418
                                     have q422 := Oom.fuse_neg _ _ _ _ _ _ q403 rfl rfl rfl false false q421
                                     have q423 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q384 (Oom.dot (Int.negSucc 139) q400 Oom.dotZ)))) _ q397 q422
                                     let q425 := Oom.L s.src.G
                                     let q426 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q425 (Oom.dot (Int.negSucc 0) q384 Oom.dotZ))
                                     have q431 := Oom.fuse_left _ _ _ _ _ _ q75 q341 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q432 := Oom.fuse_right _ _ _ _ _ _ q431 q384 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q433 := Oom.fuse_cancel _ _ _ _ _ _ q432 q425 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q434 := Oom.fuse_both _ _ _ _ _ _ q433 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q438 := fun (q424 : Oom.Miss false q426 → False) (q427 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q425 (Oom.dot (Int.ofNat 1) q341 Oom.dotZ))) → False)
                                       (q428 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q384 (Oom.dot (Int.ofNat 1) q341 Oom.dotZ)))) => have q436 := (fun (q430 : Oom.Holds false q426) =>
                                       have q435 := (Oom.fuse_pos _ _ _ _ _ _ q434 rfl rfl rfl false _ q428 q430 :); (q427 q435 :) :); (Oom.pivot _ _ (fun (q429 : Oom.Miss false q426) => q424 q429) q436 :)
                                     have q441 := fun (q439 : Oom.Miss false q426) => Oom.Laws.L_leRow _ _ (@Level.G_low c s.src) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q384 q425 _ _ rfl) q439)
                                     have q442 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Level.G_pow c s.src))
                                     have q443 := Oom.fuse_right _ _ _ _ _ _ q69 q341 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q444 := Oom.fuse_left _ _ _ _ _ _ q443 (Oom.L (2 ^ s.src.GBits) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q445 := Oom.fuse_cancel _ _ _ _ _ _ q444 q425 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q446 := Oom.fuse_both _ _ _ _ _ _ q445 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q447 := Oom.fuse_cancel _ _ _ _ _ _ q75 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q448 := Oom.fuse_cancel _ _ _ _ _ _ q447 (Oom.L (2 ^ s.src.GBits) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q449 := Oom.fuse_both _ _ _ _ _ _ q448 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q450 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ s.src.GBits :))
                                     have q451 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ s.src.GBits)) (Oom.dot (Int.ofNat 1) q341 Oom.dotZ)) :) q450
                                     have q452 := Oom.fuse_pos _ _ _ _ _ _ q449 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q451
                                     have q453 := Oom.fuse_neg _ _ _ _ _ _ q446 rfl rfl rfl false false q452
                                     have q454 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q425 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ s.src.GBits)) Oom.dotZ))) :) _ q442 q453
                                     have q455 := Oom.combine _ _ _ q396 q423 (Oom.combine _ _ _ q438 q441 q454)
                                     let q457 := Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot (Int.ofNat 1) q425 (Oom.dot (Int.negSucc 0) q341 (Oom.dot (Int.negSucc 999999999999999999999999999999999998) q26 Oom.dotZ)))
                                     have q467 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 27)
                                     have q468 := Oom.fuse_right _ _ _ _ _ _ q467 q26 (Int.negSucc 999999999999999999999999999999999998) (Int.negSucc 37037037037037037037037037037037036) rfl
                                     have q469 := Oom.fuse_cancel _ _ _ _ _ _ q468 q341 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q470 := Oom.fuse_cancel _ _ _ _ _ _ q469 q425 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q471 := Oom.fuse_both _ _ _ _ _ _ q470 Oom.dotU (Int.ofNat 0) (Int.negSucc 26) (Int.negSucc 0) rfl
                                     have q474 := fun (q456 : Oom.Miss true q346 → Oom.Miss true q349 → Oom.Miss true q350 → Oom.Miss true q351 → Oom.Miss true q457 → False) (q458 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 0) q425 (Oom.dot (Int.ofNat 1) q341 Oom.dotZ))) → False) (q459 : Oom.Miss true q346) (q460 : Oom.Miss true q349) (q461 : Oom.Miss true q350) (q462 : Oom.Miss true q351)
                                       (q463 : Oom.Miss true q30) => have q465 := (fun (q464 : Oom.Miss true q457) => q456 q459 q460 q461 q462 q464 :); have q473 := (fun (q466 : Oom.Holds true q457) =>
                                       have q472 := (Oom.fuse_pos _ _ _ _ _ _ q471 rfl rfl rfl false _ q463 q466 :); (q458 q472 :) :); (Oom.pivot _ _ q465 q473 :)
                                     let q476 := Oom.V s.src.tBits
                                     let q477 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q476 Oom.dotZ)
                                     have q486 := Oom.fuse_left _ _ _ _ _ _ q75 q81 (Int.ofNat 4) (Int.ofNat 4) rfl
                                     have q487 := Oom.fuse_left _ _ _ _ _ _ q486 q203 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                     have q488 := Oom.fuse_left _ _ _ _ _ _ q487 q238 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                     have q489 := Oom.fuse_left _ _ _ _ _ _ q488 q295 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q490 := Oom.fuse_left _ _ _ _ _ _ q489 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q491 := Oom.fuse_cancel _ _ _ _ _ _ q490 q476 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q492 := Oom.fuse_both _ _ _ _ _ _ q491 Oom.dotU (Int.negSucc 28) (Int.ofNat 0) (Int.negSucc 28) rfl
                                     have q496 := fun (q475 : Oom.Miss false q477 → False) (q478 : Oom.Miss true (Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot
                                       (Int.negSucc 0) q476 q345)) → Oom.Miss true q349 → Oom.Miss true q350 → Oom.Miss true q351 → Oom.Miss true q457 → False) (q479 : Oom.Miss true q346) (q480 : Oom.Miss true q349)
                                       (q481 : Oom.Miss true q350) (q482 : Oom.Miss true q351) (q483 : Oom.Miss true q457) => have q494 := (fun (q485 : Oom.Holds false q477) =>
                                       have q493 := (Oom.fuse_pos _ _ _ _ _ _ q492 rfl rfl rfl true _ q479 q485 :); (q478 q493 q480 q481 q482 q483 :) :); (Oom.pivot _ _ (fun (q484 : Oom.Miss false q477) => q475 q484) q494 :)
                                     let q498 := Oom.V c.h
                                     let q499 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q498 (Oom.dot (Int.negSucc 999999999999999999) q238 Oom.dotZ))
                                     let q501 := Oom.dot (Int.negSucc 0) q498 (Oom.dot (Int.negSucc 0) q476 (Oom.dot (Int.negSucc 0) q341 (Oom.dot (Int.negSucc 0) q295 q344)))
                                     let q502 := Oom.dot (Int.negSucc 28) Oom.dotU q501
                                     have q510 := Oom.fuse_right _ _ _ _ _ _ q487 q238 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                     have q511 := Oom.fuse_left _ _ _ _ _ _ q510 q295 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q512 := Oom.fuse_left _ _ _ _ _ _ q511 q341 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q513 := Oom.fuse_left _ _ _ _ _ _ q512 q476 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q514 := Oom.fuse_cancel _ _ _ _ _ _ q513 q498 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q515 := Oom.fuse_both _ _ _ _ _ _ q514 Oom.dotU (Int.negSucc 28) (Int.ofNat 0) (Int.negSucc 28) rfl
                                     have q519 := fun (q497 : Oom.Miss false q499 → False) (q500 : Oom.Miss true q502 → Oom.Miss true q349 → Oom.Miss true q350 → Oom.Miss true q351 → Oom.Miss true q457 → False) (q503 : Oom.Miss true
                                       (Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot (Int.negSucc 0) q476 q345))) (q504 : Oom.Miss true q349) (q505 : Oom.Miss true q350) (q506 : Oom.Miss true q351) (q507 : Oom.Miss true q457) =>
                                       have q517 := (fun (q509 : Oom.Holds false q499) => have q516 := (Oom.fuse_pos _ _ _ _ _ _ q515 rfl rfl rfl true _ q503 q509 :); (q500 q516 q504 q505 q506 q507 :) :);
                                       (Oom.pivot _ _ (fun (q508 : Oom.Miss false q499) => q497 q508) q517 :)
                                     have q522 := fun (q520 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q498 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dT)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                       (Scale.h_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q498 _ _ rfl) q520)
                                     have q523 := Oom.fuse_right _ _ _ _ _ _ q69 q238 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                     have q524 := Oom.fuse_left _ _ _ _ _ _ q523 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q525 := Oom.fuse_cancel _ _ _ _ _ _ q524 q498 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q526 := Oom.fuse_both _ _ _ _ _ _ q525 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q527 := Oom.fuse_cancel _ _ _ _ _ _ q75 q238 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                     have q528 := Oom.fuse_cancel _ _ _ _ _ _ q527 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q529 := Oom.fuse_both _ _ _ _ _ _ q528 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q530 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dT)) (Oom.dot (Int.negSucc 999999999999999999) q238 Oom.dotZ)))
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                     have q531 := Oom.fuse_pos _ _ _ _ _ _ q529 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q530
                                     have q532 := Oom.fuse_neg _ _ _ _ _ _ q526 rfl rfl rfl false false q531
                                     let q534 := Oom.L c.M
                                     let q535 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q534 q27)
                                     let q537 := Oom.dot (Int.negSucc 999999999999999999999999999999999999) q26 Oom.dotZ
                                     have q545 := Oom.fuse_right _ _ _ _ _ _ q75 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q546 := Oom.fuse_left _ _ _ _ _ _ q545 q295 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q547 := Oom.fuse_left _ _ _ _ _ _ q546 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q548 := Oom.fuse_cancel _ _ _ _ _ _ q547 q534 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q549 := Oom.fuse_both _ _ _ _ _ _ q548 Oom.dotU (Int.negSucc 28) (Int.ofNat 0) (Int.negSucc 28) rfl
                                     have q551 := Oom.fuse_left _ _ _ _ _ _ q545 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q552 := Oom.fuse_cancel _ _ _ _ _ _ q551 q534 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q553 := Oom.fuse_both _ _ _ _ _ _ q552 Oom.dotU (Int.negSucc 27) (Int.ofNat 0) (Int.negSucc 27) (@Eq.refl ℤ (Int.negSucc 27))
                                     have q555 := Oom.fuse_both _ _ _ _ _ _ q75 q26 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999998) rfl
                                     have q556 := Oom.fuse_left _ _ _ _ _ _ q555 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q557 := Oom.fuse_left _ _ _ _ _ _ q556 q425 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q558 := Oom.fuse_cancel _ _ _ _ _ _ q557 q534 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q559 := Oom.fuse_both _ _ _ _ _ _ q558 Oom.dotU (Int.negSucc 26) (Int.ofNat 0) (Int.negSucc 26) rfl
                                     have q563 := fun (q533 : Oom.Miss false q535 → False) (q536 : Oom.Miss true q502 → Oom.Miss true q349 → Oom.Miss true (Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot (Int.ofNat 1) q534 q348)) → Oom.Miss true
                                       (Oom.dot (Int.negSucc 27) Oom.dotU (Oom.dot (Int.ofNat 1) q534 (Oom.dot (Int.negSucc 0) q341 Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot (Int.ofNat 1) q534 (Oom.dot
                                       (Int.ofNat 1) q425 (Oom.dot (Int.negSucc 0) q341 q537)))) → False) (q538 : Oom.Miss true q502) (q539 : Oom.Miss true q349) (q540 : Oom.Miss true q350) (q541 : Oom.Miss true q351)
                                       (q542 : Oom.Miss true q457) => have q561 := (fun (q544 : Oom.Holds false q535) => have q550 := (Oom.fuse_pos _ _ _ _ _ _ q549 rfl rfl rfl true _ q540 q544 :);
                                       have q554 := (Oom.fuse_pos _ _ _ _ _ _ q553 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q541 q544 :);
                                       have q560 := (Oom.fuse_pos _ _ _ _ _ _ q559 rfl rfl rfl true _ q542 q544 :); (q536 q538 q539 q550 q554 q560 :) :); (Oom.pivot _ _ (fun (q543 : Oom.Miss false q535) => q533 q543) q561 :)
                                     have q564 := Oom.fuse_right _ _ _ _ _ _ q69 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q565 := Oom.fuse_left _ _ _ _ _ _ q564 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q566 := Oom.fuse_cancel _ _ _ _ _ _ q565 q534 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q567 := Oom.fuse_both _ _ _ _ _ _ q566 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q568 := Oom.fuse_cancel _ _ _ _ _ _ q75 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q569 := Oom.fuse_cancel _ _ _ _ _ _ q568 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q570 := Oom.fuse_both _ _ _ _ _ _ q569 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q571 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M :))
                                     have q572 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.M)) q27) :) q571
                                     have q573 := Oom.fuse_pos _ _ _ _ _ _ q570 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q572
                                     have q574 := Oom.fuse_neg _ _ _ _ _ _ q567 rfl rfl rfl false false q573
                                     have q575 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q534 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.M)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _
                                       (Scale.M_upper c)) q574
                                     let q577 := Oom.L q7
                                     let q578 := Oom.dot (Int.ofNat 10000) q203 (Oom.dot (Int.negSucc 3) q81 Oom.dotZ)
                                     let q579 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q577 (Oom.dot (Int.ofNat 1) q498 (Oom.dot (Int.ofNat 1) q476 q578)))
                                     let q581 := Oom.dot (Int.ofNat 1) q577 q501
                                     let q582 := Oom.dot (Int.negSucc 28) Oom.dotU q581
                                     let q583 := Oom.dot (Int.ofNat 1) q577 (Oom.dot (Int.ofNat 1) q534 q501)
                                     let q584 := Oom.dot (Int.negSucc 28) Oom.dotU q583
                                     let q585 := Oom.dot (Int.negSucc 0) q341 q344
                                     let q586 := Oom.dot (Int.negSucc 0) q498 (Oom.dot (Int.negSucc 0) q476 q585)
                                     let q587 := Oom.dot (Int.ofNat 1) q577 (Oom.dot (Int.ofNat 1) q534 q586)
                                     let q588 := Oom.dot (Int.negSucc 27) Oom.dotU q587
                                     let q589 := Oom.dot (Int.ofNat 1) q577 (Oom.dot (Int.ofNat 1) q534 (Oom.dot (Int.negSucc 0) q498 (Oom.dot (Int.negSucc 0) q476 (Oom.dot (Int.ofNat 1) q425 (Oom.dot (Int.negSucc 0) q341 (Oom.dot
                                       (Int.negSucc 9999) q203 (Oom.dot (Int.ofNat 4) q81 q537)))))))
                                     let q590 := Oom.dot (Int.negSucc 26) Oom.dotU q589
                                     have q598 := Oom.fuse_cancel _ _ _ _ _ _ q75 q81 (Int.ofNat 4) (Int.negSucc 3) rfl
                                     have q599 := Oom.fuse_cancel _ _ _ _ _ _ q598 q203 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                     have q600 := Oom.fuse_left _ _ _ _ _ _ q599 q295 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q601 := Oom.fuse_left _ _ _ _ _ _ q600 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q602 := Oom.fuse_cancel _ _ _ _ _ _ q601 q476 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q603 := Oom.fuse_cancel _ _ _ _ _ _ q602 q498 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q604 := Oom.fuse_cancel _ _ _ _ _ _ q603 q577 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q605 := Oom.fuse_both _ _ _ _ _ _ q604 Oom.dotU (Int.negSucc 28) (Int.ofNat 0) (Int.negSucc 28) rfl
                                     have q607 := Oom.fuse_left _ _ _ _ _ _ q603 q534 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q608 := Oom.fuse_cancel _ _ _ _ _ _ q607 q577 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q609 := Oom.fuse_both _ _ _ _ _ _ q608 Oom.dotU (Int.negSucc 28) (Int.ofNat 0) (Int.negSucc 28) (@Eq.refl ℤ (Int.negSucc 28))
                                     have q611 := Oom.fuse_left _ _ _ _ _ _ q599 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q612 := Oom.fuse_cancel _ _ _ _ _ _ q611 q476 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q613 := Oom.fuse_cancel _ _ _ _ _ _ q612 q498 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q614 := Oom.fuse_left _ _ _ _ _ _ q613 q534 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q615 := Oom.fuse_cancel _ _ _ _ _ _ q614 q577 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q616 := Oom.fuse_both _ _ _ _ _ _ q615 Oom.dotU (Int.negSucc 27) (Int.ofNat 0) (Int.negSucc 27) rfl
                                     have q618 := Oom.fuse_left _ _ _ _ _ _ q75 q26 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                     have q619 := Oom.fuse_cancel _ _ _ _ _ _ q618 q81 (Int.ofNat 4) (Int.negSucc 3) rfl
                                     have q620 := Oom.fuse_cancel _ _ _ _ _ _ q619 q203 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                     have q621 := Oom.fuse_left _ _ _ _ _ _ q620 q341 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q622 := Oom.fuse_left _ _ _ _ _ _ q621 q425 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q623 := Oom.fuse_cancel _ _ _ _ _ _ q622 q476 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q624 := Oom.fuse_cancel _ _ _ _ _ _ q623 q498 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q625 := Oom.fuse_left _ _ _ _ _ _ q624 q534 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q626 := Oom.fuse_cancel _ _ _ _ _ _ q625 q577 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q627 := Oom.fuse_both _ _ _ _ _ _ q626 Oom.dotU (Int.negSucc 26) (Int.ofNat 0) (Int.negSucc 26) rfl
                                     have q631 := fun (q576 : Oom.Miss false q579 → False) (q580 : Oom.Miss true q502 → Oom.Miss true q582 → Oom.Miss true q584 → Oom.Miss true q588 → Oom.Miss true q590 → False) (q591 : Oom.Miss true q502)
                                       (q592 : Oom.Miss true q349) (q593 : Oom.Miss true (Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot (Int.ofNat 1) q534 q348))) (q594 : Oom.Miss true (Oom.dot (Int.negSucc 27) Oom.dotU (Oom.dot
                                       (Int.ofNat 1) q534 (Oom.dot (Int.negSucc 0) q341 Oom.dotZ)))) (q595 : Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot (Int.ofNat 1) q534 (Oom.dot (Int.ofNat 1) q425 (Oom.dot
                                       (Int.negSucc 0) q341 q537))))) => have q629 := (fun (q597 : Oom.Holds false q579) => have q606 := (Oom.fuse_pos _ _ _ _ _ _ q605 rfl rfl rfl true _ q592 q597 :);
                                       have q610 := (Oom.fuse_pos _ _ _ _ _ _ q609 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q593 q597 :);
                                       have q617 := (Oom.fuse_pos _ _ _ _ _ _ q616 rfl rfl rfl true _ q594 q597 :); have q628 := (Oom.fuse_pos _ _ _ _ _ _ q627 rfl rfl rfl true _ q595 q597 :); (q580 q591 q606 q610 q617 q628 :) :);
                                       (Oom.pivot _ _ (fun (q596 : Oom.Miss false q579) => q576 q596) q629 :)
                                     have q632 := Oom.Laws.L_leRow _ _ (Oom.eq_le q7 _ (@Eq.refl ℕ (s.src.t * c.P)))
                                     have q633 := Oom.fuse_right _ _ _ _ _ _ q69 q81 (Int.negSucc 3) (Int.ofNat 4) rfl
                                     have q634 := Oom.fuse_right _ _ _ _ _ _ q633 q203 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                     have q635 := Oom.fuse_right _ _ _ _ _ _ q634 q476 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q636 := Oom.fuse_right _ _ _ _ _ _ q635 q498 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     let q637 := Oom.L (s.src.t * c.P)
                                     have q638 := Oom.fuse_left _ _ _ _ _ _ q636 q637 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q639 := Oom.fuse_cancel _ _ _ _ _ _ q638 q577 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q640 := Oom.fuse_both _ _ _ _ _ _ q639 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q641 := Oom.fuse_cancel _ _ _ _ _ _ q599 q476 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q642 := Oom.fuse_cancel _ _ _ _ _ _ q641 q498 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q643 := Oom.fuse_cancel _ _ _ _ _ _ q642 q637 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q644 := Oom.fuse_both _ _ _ _ _ _ q643 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     let q646 := Oom.L c.P
                                     let q647 := Oom.L s.src.t
                                     let q649 := Oom.dot (Int.negSucc 0) q637 Oom.dotZ
                                     have q650 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (s.src.t * c.P))
                                     have q652 := fun (q645 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q637 (Oom.dot (Int.ofNat 1) q646 (Oom.dot (Int.ofNat 1) q647 Oom.dotZ))))) (q648 : Oom.Miss false (Oom.dot
                                       (Int.negSucc 0) Oom.dotU q649)) => And.left q650 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q637 _ _ _ (@Oom.Order.step _ _ q647 q646 _ _ rfl) rfl) q645) q648
                                     have q653 := Oom.fuse_left _ _ _ _ _ _ q635 q647 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q654 := Oom.fuse_right _ _ _ _ _ _ q653 q498 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q655 := Oom.fuse_left _ _ _ _ _ _ q654 q646 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q656 := Oom.fuse_cancel _ _ _ _ _ _ q655 q637 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q657 := Oom.fuse_both _ _ _ _ _ _ q656 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q658 := Oom.fuse_left _ _ _ _ _ _ q599 q476 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q659 := Oom.fuse_left _ _ _ _ _ _ q658 q647 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q660 := Oom.fuse_cancel _ _ _ _ _ _ q659 q498 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q661 := Oom.fuse_cancel _ _ _ _ _ _ q660 q646 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q662 := Oom.fuse_both _ _ _ _ _ _ q661 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q663 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Level.t_pow c s.src))
                                     have q664 := Oom.fuse_right _ _ _ _ _ _ q69 q476 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q665 := Oom.fuse_left _ _ _ _ _ _ q664 (Oom.L (2 ^ s.src.tBits) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q666 := Oom.fuse_cancel _ _ _ _ _ _ q665 q647 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q667 := Oom.fuse_both _ _ _ _ _ _ q666 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q668 := Oom.fuse_cancel _ _ _ _ _ _ q75 q476 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q669 := Oom.fuse_cancel _ _ _ _ _ _ q668 (Oom.L (2 ^ s.src.tBits) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q670 := Oom.fuse_both _ _ _ _ _ _ q669 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q671 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ s.src.tBits :))
                                     have q672 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ s.src.tBits)) (Oom.dot (Int.ofNat 1) q476 Oom.dotZ)) :) q671
                                     have q673 := Oom.fuse_pos _ _ _ _ _ _ q670 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q672
                                     have q674 := Oom.fuse_neg _ _ _ _ _ _ q667 rfl rfl rfl false false q673
                                     have q675 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q647 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ s.src.tBits)) Oom.dotZ))) :) _ q663 q674
                                     have q676 := Oom.fuse_cancel _ _ _ _ _ _ q668 q647 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q677 := Oom.fuse_both _ _ _ _ _ _ q676 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q678 := Oom.fuse_pos _ _ _ _ _ _ q677 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q675)
                                     have q679 := Oom.fuse_right _ _ _ _ _ _ q634 q498 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     let q680 := 2 ^ c.h
                                     let q681 := Oom.L (q680 * c.h / c.s ^ 4)
                                     have q682 := Oom.fuse_left _ _ _ _ _ _ q679 q681 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q683 := Oom.fuse_cancel _ _ _ _ _ _ q682 q646 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q684 := Oom.fuse_both _ _ _ _ _ _ q683 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     let q686 := Oom.L (c.s ^ 4)
                                     let q687 := Oom.L (q680 * c.h)
                                     let q689 := Oom.dot (Int.negSucc 0) q681 Oom.dotZ
                                     have q691 := fun (q685 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q681 (Oom.dot (Int.negSucc 0) q686 (Oom.dot (Int.ofNat 1) q687 Oom.dotZ))))) (q688 : Oom.Miss false
                                       (Oom.dot (Int.negSucc 0) Oom.dotU q689)) => And.left (@Oom.Laws.L_div_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q681 _ _ _ (@Oom.Order.step _ _ q687 q686 _ _ rfl) rfl) q685) q688
                                     have q692 := Oom.fuse_left _ _ _ _ _ _ q679 q687 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q693 := Oom.fuse_left _ _ _ _ _ _ q692 q686 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q694 := Oom.fuse_cancel _ _ _ _ _ _ q693 q681 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q695 := Oom.fuse_both _ _ _ _ _ _ q694 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q696 := Oom.fuse_left _ _ _ _ _ _ q598 q203 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                     have q697 := Oom.fuse_left _ _ _ _ _ _ q696 q498 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q698 := Oom.fuse_left _ _ _ _ _ _ q697 q687 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q699 := Oom.fuse_cancel _ _ _ _ _ _ q698 q686 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q700 := Oom.fuse_both _ _ _ _ _ _ q699 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q701 := Oom.fuse_cancel _ _ _ _ _ _ q75 q203 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                     have q702 := Oom.fuse_cancel _ _ _ _ _ _ q701 q498 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q703 := Oom.fuse_cancel _ _ _ _ _ _ q702 q687 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q704 := Oom.fuse_both _ _ _ _ _ _ q703 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     let q706 := Oom.L c.h
                                     let q708 := Oom.dot (Int.negSucc 0) q687 Oom.dotZ
                                     have q709 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q680 * c.h))
                                     have q711 := fun (q705 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q687 (Oom.dot (Int.ofNat 1) q706 (Oom.dot (Int.ofNat 1) (Oom.L q680) Oom.dotZ))))) (q707 : Oom.Miss false
                                       (Oom.dot (Int.negSucc 0) Oom.dotU q708)) => And.left q709 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q687 _ _ _ (@Oom.Order.step _ _ _ q706 _ _ rfl) rfl) q705) q707
                                     have q712 := Oom.fuse_right _ _ _ _ _ _ q69 q203 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                     have q713 := Oom.fuse_right _ _ _ _ _ _ q712 q498 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q714 := Oom.fuse_left _ _ _ _ _ _ q713 (Oom.L q680) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q715 := Oom.fuse_left _ _ _ _ _ _ q714 q706 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q716 := Oom.fuse_cancel _ _ _ _ _ _ q715 q687 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q717 := Oom.fuse_both _ _ _ _ _ _ q716 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q718 := Oom.fuse_left _ _ _ _ _ _ q701 q498 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q719 := Oom.fuse_left _ _ _ _ _ _ q718 (Oom.L q680) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q720 := Oom.fuse_cancel _ _ _ _ _ _ q719 q706 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q721 := Oom.fuse_both _ _ _ _ _ _ q720 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q722 := Oom.fuse_cancel _ _ _ _ _ _ q75 q498 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q723 := Oom.fuse_cancel _ _ _ _ _ _ q722 (Oom.L q680) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q724 := Oom.fuse_both _ _ _ _ _ _ q723 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q725 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q680) (Oom.dot (Int.ofNat 1) q498 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q680))
                                     have q726 := Oom.fuse_pos _ _ _ _ _ _ q724 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q725
                                     have q727 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.h_eq c))
                                     have q728 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                     have q729 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                                     have q730 := Oom.fuse_right _ _ _ _ _ _ q729 q203 (Int.ofNat 10000) (Int.negSucc 0) rfl
                                     have q731 := Oom.fuse_left _ _ _ _ _ _ q730 (Oom.L c.p) (Int.ofNat 10000) (Int.ofNat 1) rfl
                                     let q732 := Oom.L (c.p ^ shield 10000)
                                     have q733 := Oom.fuse_cancel _ _ _ _ _ _ q731 q732 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q734 := Oom.fuse_both _ _ _ _ _ _ q733 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q735 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                     have q736 := Oom.fuse_right _ _ _ _ _ _ q69 q203 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q737 := Oom.fuse_left _ _ _ _ _ _ q736 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q738 := Oom.fuse_cancel _ _ _ _ _ _ q737 (Oom.L c.p) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q739 := Oom.fuse_both _ _ _ _ _ _ q738 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q740 := Oom.fuse_cancel _ _ _ _ _ _ q75 q203 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q741 := Oom.fuse_cancel _ _ _ _ _ _ q740 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q742 := Oom.fuse_both _ _ _ _ _ _ q741 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q743 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                     have q744 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.ofNat 1) q203 Oom.dotZ)) :) q743
                                     have q745 := Oom.fuse_pos _ _ _ _ _ _ q742 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q744
                                     have q746 := Oom.fuse_neg _ _ _ _ _ _ q739 rfl rfl rfl false false q745
                                     have q747 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.p) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :) _ q735 q746
                                     have q748 := Oom.fuse_cancel _ _ _ _ _ _ q740 (Oom.L c.p) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q749 := Oom.fuse_both _ _ _ _ _ _ q748 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q750 := Oom.fuse_pos _ _ _ _ _ _ q749 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q747)
                                     have q751 := Oom.fuse_neg _ _ _ _ _ _ q734 rfl rfl rfl false false q750
                                     have q752 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                                     have q753 := Oom.fuse_right _ _ _ _ _ _ q752 q81 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                                     have q754 := Oom.fuse_cancel _ _ _ _ _ _ q753 q203 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                     have q755 := Oom.fuse_both _ _ _ _ _ _ q754 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q756 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
                                     have q757 := Oom.fuse_right _ _ _ _ _ _ q756 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                     have q758 := Oom.fuse_cancel _ _ _ _ _ _ q757 q81 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q759 := Oom.fuse_both _ _ _ _ _ _ q758 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q760 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q68 q79)
                                     have q761 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                       (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                     have q762 := Oom.fuse_cancel _ _ _ _ _ _ q761 q26 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q763 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q764 := Oom.fuse_both _ _ _ _ _ _ q762 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q763
                                     have q765 := Oom.fuse_pos _ _ _ _ _ _ q764 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q760
                                     have q766 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q122 q201)
                                     have q767 := Oom.fuse_pos _ _ _ _ _ _ q759 rfl rfl rfl true _ q765 q766
                                     have q768 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q226 q236)
                                     have q769 := Oom.fuse_pos _ _ _ _ _ _ q755 rfl rfl rfl true _ q767 q768
                                     have q770 := Oom.fuse_cancel _ _ _ _ _ _ q712 q732 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q771 := Oom.fuse_both _ _ _ _ _ _ q770 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q772 := Oom.fuse_neg _ _ _ _ _ _ q771 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q769
                                     let q773 := Oom.dot (Int.negSucc 0) q732 Oom.dotZ
                                     have q774 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q732 (Oom.dot (Int.ofNat 10000) (Oom.L c.p) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                       (Int.negSucc 0) Oom.dotU q773)) _ q728 q751 q772
                                     have q775 := Oom.fuse_cancel _ _ _ _ _ _ q701 q732 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q776 := Oom.fuse_both _ _ _ _ _ _ q775 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q777 := Oom.fuse_pos _ _ _ _ _ _ q776 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q774)
                                     have q778 := Oom.fuse_left _ _ _ _ _ _ q712 q732 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q779 := Oom.fuse_cancel _ _ _ _ _ _ q778 q706 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q780 := Oom.fuse_both _ _ _ _ _ _ q779 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q781 := Oom.fuse_neg _ _ _ _ _ _ q780 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q777
                                     have q782 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q706 (Oom.dot (Int.ofNat 1) q732 Oom.dotZ)))) _ q727 q781
                                     have q783 := Oom.fuse_pos _ _ _ _ _ _ q721 rfl rfl rfl true _ q726 (Oom.FM.Forward.toHolds _ _ q782)
                                     have q784 := Oom.fuse_neg _ _ _ _ _ _ q717 rfl rfl rfl false false q783
                                     have q785 := Oom.fuse_left _ _ _ _ _ _ q75 q203 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                     have q786 := Oom.fuse_right _ _ _ _ _ _ q785 q238 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                     have q787 := Oom.fuse_cancel _ _ _ _ _ _ q786 q498 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q788 := Oom.fuse_both _ _ _ _ _ _ q787 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q789 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000) (Int.ofNat 1)
                                     have q790 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                     have q791 := Oom.fuse_right _ _ _ _ _ _ q789 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q790
                                     have q792 := Oom.fuse_cancel _ _ _ _ _ _ q791 q81 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q793 := Oom.fuse_both _ _ _ _ _ _ q792 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q794 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                     have q795 := Oom.fuse_cancel _ _ _ _ _ _ q794 q26
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q796 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q797 := Oom.fuse_both _ _ _ _ _ _ q795 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q796
                                     have q798 := Oom.fuse_pos _ _ _ _ _ _ q797 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q760
                                     have q799 := Oom.fuse_pos _ _ _ _ _ _ q793 rfl rfl rfl true _ q798 q766
                                     have q800 := Oom.fuse_right _ _ _ _ _ _ q214 q81 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) rfl
                                     have q801 := Oom.fuse_cancel _ _ _ _ _ _ q800 q203 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q802 := Oom.fuse_both _ _ _ _ _ _ q801 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q803 := Oom.fuse_pos _ _ _ _ _ _ q802 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q799 q768
                                     have q804 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q261 q293)
                                     have q805 := Oom.fuse_both _ _ _ _ _ _ q248 q203 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                     have q806 := Oom.fuse_cancel _ _ _ _ _ _ q805 q238 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q807 := Oom.fuse_both _ _ _ _ _ _ q806 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q808 := Oom.fuse_pos _ _ _ _ _ _ q807 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q803 q804
                                     have q809 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q522 q532)
                                     have q810 := Oom.fuse_pos _ _ _ _ _ _ q788 rfl rfl rfl true _ q808 q809
                                     have q811 := Oom.fuse_cancel _ _ _ _ _ _ q713 q687 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q812 := Oom.fuse_both _ _ _ _ _ _ q811 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q813 := Oom.fuse_neg _ _ _ _ _ _ q812 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q810
                                     have q814 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q711 q784 q813)
                                     have q815 := Oom.fuse_pos _ _ _ _ _ _ q704 rfl rfl rfl true _ Oom.miss_zero q814
                                     have q816 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                     have q817 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                                     have q818 := Oom.fuse_right _ _ _ _ _ _ q817 q81 (Int.negSucc 3) (Int.ofNat 1) rfl
                                     have q819 := Oom.fuse_left _ _ _ _ _ _ q818 q400 (Int.negSucc 3) (Int.negSucc 0) rfl
                                     have q820 := Oom.fuse_cancel _ _ _ _ _ _ q819 q686 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q821 := Oom.fuse_both _ _ _ _ _ _ q820 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q822 := Oom.fuse_neg _ _ _ _ _ _ q821 rfl rfl rfl false false q421
                                     have q823 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q686 (Oom.dot (Int.negSucc 3) q400 Oom.dotZ)))) _ q816 q822
                                     have q824 := Oom.fuse_pos _ _ _ _ _ _ q700 rfl rfl rfl true _ q815 (Oom.FM.Forward.toHolds _ _ q823)
                                     have q825 := Oom.fuse_neg _ _ _ _ _ _ q695 rfl rfl rfl false false q824
                                     have q826 := Oom.fuse_left _ _ _ _ _ _ q248 q81 (Int.ofNat 4) (Int.ofNat 4) rfl
                                     have q827 := Oom.fuse_both _ _ _ _ _ _ q826 q203 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                     have q828 := Oom.fuse_cancel _ _ _ _ _ _ q827 q238 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q829 := Oom.fuse_both _ _ _ _ _ _ q828 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q830 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                                     have q831 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                                     have q832 := Oom.fuse_right _ _ _ _ _ _ q830 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q831
                                     have q833 := Oom.fuse_cancel _ _ _ _ _ _ q832 q81 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q834 := Oom.fuse_both _ _ _ _ _ _ q833 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q835 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                     have q836 := Oom.fuse_cancel _ _ _ _ _ _ q835 q26
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q837 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q838 := Oom.fuse_both _ _ _ _ _ _ q836 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q837
                                     have q839 := Oom.fuse_pos _ _ _ _ _ _ q838 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q760
                                     have q840 := Oom.fuse_pos _ _ _ _ _ _ q834 rfl rfl rfl true _ q839 q766
                                     have q841 := Oom.fuse_both _ _ _ _ _ _ q214 q81 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
                                     have q842 := Oom.fuse_cancel _ _ _ _ _ _ q841 q203 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q843 := Oom.fuse_both _ _ _ _ _ _ q842 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q844 := Oom.fuse_pos _ _ _ _ _ _ q843 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q840 q768
                                     have q845 := Oom.fuse_pos _ _ _ _ _ _ q829 rfl rfl rfl true _ q844 q804
                                     have q846 := Oom.fuse_cancel _ _ _ _ _ _ q510 q498 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q847 := Oom.fuse_both _ _ _ _ _ _ q846 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q848 := Oom.fuse_pos _ _ _ _ _ _ q847 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q845 q809
                                     have q849 := Oom.fuse_cancel _ _ _ _ _ _ q679 q681 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q850 := Oom.fuse_both _ _ _ _ _ _ q849 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q851 := Oom.fuse_neg _ _ _ _ _ _ q850 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q848
                                     have q852 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q691 q825 q851)
                                     have q853 := Oom.fuse_cancel _ _ _ _ _ _ q599 q498 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q854 := Oom.fuse_cancel _ _ _ _ _ _ q853 q681 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q855 := Oom.fuse_both _ _ _ _ _ _ q854 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q856 := Oom.fuse_pos _ _ _ _ _ _ q855 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q852
                                     have q857 := Oom.fuse_neg _ _ _ _ _ _ q684 rfl rfl rfl false false q856
                                     have q858 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q646 (Oom.dot (Int.ofNat 1) q681 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                                       (@Scale.P_eq c))) q857
                                     have q859 := Oom.fuse_pos _ _ _ _ _ _ q662 rfl rfl rfl true _ q678 (Oom.FM.Forward.toHolds _ _ q858)
                                     have q860 := Oom.fuse_neg _ _ _ _ _ _ q657 rfl rfl rfl false false q859
                                     have q861 := Oom.fuse_left _ _ _ _ _ _ q510 q476 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q862 := Oom.fuse_cancel _ _ _ _ _ _ q861 q498 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q863 := Oom.fuse_both _ _ _ _ _ _ q862 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q864 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor s.src.tBits)
                                     have q865 := Oom.fuse_cancel _ _ _ _ _ _ q488 q476 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q866 := Oom.fuse_both _ _ _ _ _ _ q865 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q867 := Oom.fuse_pos _ _ _ _ _ _ q866 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q845 q864
                                     have q868 := Oom.fuse_pos _ _ _ _ _ _ q863 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q867 q809
                                     have q869 := Oom.fuse_cancel _ _ _ _ _ _ q636 q637 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q870 := Oom.fuse_both _ _ _ _ _ _ q869 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q871 := Oom.fuse_neg _ _ _ _ _ _ q870 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q868
                                     have q872 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q652 q860 q871)
                                     have q873 := Oom.fuse_pos _ _ _ _ _ _ q644 rfl rfl rfl true _ Oom.miss_zero q872
                                     have q874 := Oom.fuse_neg _ _ _ _ _ _ q640 rfl rfl rfl false false q873
                                     have q875 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q577 (Oom.dot (Int.ofNat 1) q637 Oom.dotZ)))) _ q632 q874
                                     let q877 := Oom.L q4
                                     let q878 := Oom.dot (Int.ofNat 28) Oom.dotU (Oom.dot (Int.negSucc 0) q877 (Oom.dot (Int.ofNat 1) q498 (Oom.dot (Int.ofNat 1) q476 (Oom.dot (Int.ofNat 1) q341 (Oom.dot (Int.ofNat 1) q295 q578)))))
                                     let q880 := Oom.dot (Int.negSucc 27) Oom.dotU (Oom.dot (Int.ofNat 1) q877 q501)
                                     have q888 := Oom.fuse_cancel _ _ _ _ _ _ q599 q295 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q889 := Oom.fuse_cancel _ _ _ _ _ _ q888 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q890 := Oom.fuse_cancel _ _ _ _ _ _ q889 q476 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q891 := Oom.fuse_cancel _ _ _ _ _ _ q890 q498 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q892 := Oom.fuse_cancel _ _ _ _ _ _ q891 q877 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q893 := Oom.fuse_both _ _ _ _ _ _ q892 Oom.dotU (Int.negSucc 27) (Int.ofNat 28) (Int.ofNat 0) rfl
                                     have q897 := fun (q876 : Oom.Miss false q878 → False) (q879 : Oom.Miss true q880 → Oom.Miss true q502 → Oom.Miss true q582 → Oom.Miss true q584 → Oom.Miss true q588 → Oom.Miss true q590 → False)
                                       (q881 : Oom.Miss true q502) (q882 : Oom.Miss true q582) (q883 : Oom.Miss true q584) (q884 : Oom.Miss true q588) (q885 : Oom.Miss true q590) => have q895 := (fun (q887 : Oom.Holds false q878) =>
                                       have q894 := (Oom.fuse_pos _ _ _ _ _ _ q893 rfl rfl rfl true _ Oom.miss_zero q887 :); (q879 q894 q881 q882 q883 q884 q885 :) :); (Oom.pivot _ _ (fun (q886 : Oom.Miss false q878) => q876 q886) q895 :)
                                     have q898 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q4))
                                     have q899 := Oom.fuse_right _ _ _ _ _ _ q634 q295 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q900 := Oom.fuse_right _ _ _ _ _ _ q899 q341 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q901 := Oom.fuse_right _ _ _ _ _ _ q900 q476 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q902 := Oom.fuse_right _ _ _ _ _ _ q901 q498 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     let q903 := Oom.L q2
                                     have q904 := Oom.fuse_left _ _ _ _ _ _ q902 q903 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q905 := Oom.fuse_left _ _ _ _ _ _ q904 (Oom.L (256 * radixExtra)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q906 := Oom.fuse_cancel _ _ _ _ _ _ q905 q877 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q907 := Oom.fuse_both _ _ _ _ _ _ q906 Oom.dotU (Int.ofNat 0) (Int.ofNat 28) (Int.negSucc 27) rfl
                                     have q908 := Oom.fuse_left _ _ _ _ _ _ q487 q295 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q909 := Oom.fuse_left _ _ _ _ _ _ q908 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q910 := Oom.fuse_left _ _ _ _ _ _ q909 q476 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q911 := Oom.fuse_left _ _ _ _ _ _ q910 q498 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q912 := Oom.fuse_left _ _ _ _ _ _ q911 q903 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q913 := Oom.fuse_cancel _ _ _ _ _ _ q912 (Oom.L (256 * radixExtra)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q914 := Oom.fuse_both _ _ _ _ _ _ q913 Oom.dotU (Int.negSucc 27) (Int.ofNat 28) (Int.ofNat 0) rfl
                                     let q916 := Oom.L (Level.volume s.src)
                                     let q918 := Oom.dot (Int.negSucc 0) q903 Oom.dotZ
                                     let q919 := Oom.dot (Int.negSucc 0) Oom.dotU q918
                                     have q921 := fun (q915 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q903 (Oom.dot (Int.ofNat 1) q916 (Oom.dot (Int.ofNat 1) q295 Oom.dotZ))))) (q917 : Oom.Miss false q919) =>
                                       And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q2)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q903 _ _ _ (@Oom.Order.step _ _ q295 q916 _ _ rfl) rfl) q915) q917
                                     have q922 := Oom.fuse_cancel _ _ _ _ _ _ q634 q295 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q923 := Oom.fuse_right _ _ _ _ _ _ q922 q341 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q924 := Oom.fuse_right _ _ _ _ _ _ q923 q476 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q925 := Oom.fuse_right _ _ _ _ _ _ q924 q498 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q926 := Oom.fuse_left _ _ _ _ _ _ q925 q916 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q927 := Oom.fuse_cancel _ _ _ _ _ _ q926 q903 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q928 := Oom.fuse_both _ _ _ _ _ _ q927 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q929 := Oom.fuse_cancel _ _ _ _ _ _ q599 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q930 := Oom.fuse_cancel _ _ _ _ _ _ q929 q476 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q931 := Oom.fuse_cancel _ _ _ _ _ _ q930 q498 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q932 := Oom.fuse_cancel _ _ _ _ _ _ q931 q916 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q933 := Oom.fuse_both _ _ _ _ _ _ q932 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q934 := Oom.eq_le (Level.volume s.src) _ (@Eq.refl ℕ (s.src.G * q7))
                                     let q935 := Oom.L (s.src.G * q7)
                                     have q936 := Oom.fuse_right _ _ _ _ _ _ q634 q341 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q937 := Oom.fuse_right _ _ _ _ _ _ q936 q476 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q938 := Oom.fuse_right _ _ _ _ _ _ q937 q498 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q939 := Oom.fuse_left _ _ _ _ _ _ q938 q935 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q940 := Oom.fuse_cancel _ _ _ _ _ _ q939 q916 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q941 := Oom.fuse_both _ _ _ _ _ _ q940 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     let q944 := Oom.dot (Int.negSucc 0) q935 Oom.dotZ
                                     have q945 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (s.src.G * q7))
                                     have q947 := fun (q942 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q935 (Oom.dot (Int.ofNat 1) q577 (Oom.dot (Int.ofNat 1) q425 Oom.dotZ))))) (q943 : Oom.Miss false (Oom.dot
                                       (Int.negSucc 0) Oom.dotU q944)) => And.left q945 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q935 _ _ _ (@Oom.Order.step _ _ q425 q577 _ _ rfl) rfl) q942) q943
                                     have q948 := Oom.fuse_left _ _ _ _ _ _ q936 q425 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q949 := Oom.fuse_right _ _ _ _ _ _ q948 q476 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q950 := Oom.fuse_right _ _ _ _ _ _ q949 q498 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q951 := Oom.fuse_left _ _ _ _ _ _ q950 q577 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q952 := Oom.fuse_cancel _ _ _ _ _ _ q951 q935 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q953 := Oom.fuse_both _ _ _ _ _ _ q952 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q954 := Oom.fuse_left _ _ _ _ _ _ q611 q425 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q955 := Oom.fuse_cancel _ _ _ _ _ _ q954 q476 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q956 := Oom.fuse_cancel _ _ _ _ _ _ q955 q498 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q957 := Oom.fuse_cancel _ _ _ _ _ _ q956 q577 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q958 := Oom.fuse_both _ _ _ _ _ _ q957 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q959 := Oom.fuse_pos _ _ _ _ _ _ q958 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q447 q425 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                                       (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ q454)) (Oom.FM.Forward.toHolds _ _ q875)
                                     have q960 := Oom.fuse_neg _ _ _ _ _ _ q953 rfl rfl rfl false false q959
                                     have q961 := Oom.fuse_left _ _ _ _ _ _ q510 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q962 := Oom.fuse_left _ _ _ _ _ _ q961 q476 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q963 := Oom.fuse_cancel _ _ _ _ _ _ q962 q498 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q964 := Oom.fuse_both _ _ _ _ _ _ q963 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q965 := Oom.fuse_left _ _ _ _ _ _ q488 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q966 := Oom.fuse_cancel _ _ _ _ _ _ q965 q476 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q967 := Oom.fuse_both _ _ _ _ _ _ q966 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q968 := Oom.fuse_cancel _ _ _ _ _ _ q488 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q969 := Oom.fuse_both _ _ _ _ _ _ q968 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q970 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor s.src.GBits)
                                     have q971 := Oom.fuse_pos _ _ _ _ _ _ q969 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q845 q970
                                     have q972 := Oom.fuse_pos _ _ _ _ _ _ q967 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q971 q864
                                     have q973 := Oom.fuse_pos _ _ _ _ _ _ q964 rfl rfl rfl true _ q972 q809
                                     have q974 := Oom.fuse_cancel _ _ _ _ _ _ q938 q935 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q975 := Oom.fuse_both _ _ _ _ _ _ q974 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q976 := Oom.fuse_neg _ _ _ _ _ _ q975 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q973
                                     have q977 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q947 q960 q976)
                                     have q978 := Oom.fuse_cancel _ _ _ _ _ _ q931 q935 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q979 := Oom.fuse_both _ _ _ _ _ _ q978 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q980 := Oom.fuse_pos _ _ _ _ _ _ q979 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q977
                                     have q981 := Oom.fuse_neg _ _ _ _ _ _ q941 rfl rfl rfl false false q980
                                     have q982 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q916 (Oom.dot (Int.ofNat 1) q935 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q934) q981
                                     have q983 := Oom.fuse_pos _ _ _ _ _ _ q933 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q982)
                                     have q984 := Oom.fuse_neg _ _ _ _ _ _ q928 rfl rfl rfl false false q983
                                     have q985 := Oom.fuse_left _ _ _ _ _ _ q306 q81 (Int.ofNat 4) (Int.ofNat 4) rfl
                                     have q986 := Oom.fuse_left _ _ _ _ _ _ q985 q203 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                     have q987 := Oom.fuse_left _ _ _ _ _ _ q986 q238 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                     have q988 := Oom.fuse_cancel _ _ _ _ _ _ q987 q295 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q989 := Oom.fuse_both _ _ _ _ _ _ q988 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q990 := Oom.fuse_left _ _ _ _ _ _ q249 q81 (Int.ofNat 4) (Int.ofNat 4) rfl
                                     have q991 := Oom.fuse_both _ _ _ _ _ _ q990 q203 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                     have q992 := Oom.fuse_cancel _ _ _ _ _ _ q991 q238 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q993 := Oom.fuse_both _ _ _ _ _ _ q992 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q994 := Oom.fuse_left _ _ _ _ _ _ q830 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q995 := Oom.fuse_right _ _ _ _ _ _ q994 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q831
                                     have q996 := Oom.fuse_cancel _ _ _ _ _ _ q995 q81 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q997 := Oom.fuse_both _ _ _ _ _ _ q996 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q998 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                                       (Int.ofNat 1)
                                     have q999 := Oom.fuse_left _ _ _ _ _ _ q998 q11 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1000 := Oom.fuse_cancel _ _ _ _ _ _ q999 q26
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1001 := Oom.fuse_both _ _ _ _ _ _ q1000 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999)
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q837
                                     have q1002 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor s.cellsBits)
                                     have q1003 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                     have q1004 := Oom.fuse_cancel _ _ _ _ _ _ q1003 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1005 := Oom.fuse_both _ _ _ _ _ _ q1004 Oom.dotU
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 0)
                                       (Int.negSucc 0) q837
                                     have q1006 := Oom.fuse_pos _ _ _ _ _ _ q1005 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1002
                                     have q1007 := Oom.fuse_pos _ _ _ _ _ _ q1001 rfl rfl rfl true _ q1006 q760
                                     have q1008 := Oom.fuse_pos _ _ _ _ _ _ q997 rfl rfl rfl true _ q1007 q766
                                     have q1009 := Oom.fuse_both _ _ _ _ _ _ q215 q81 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
                                     have q1010 := Oom.fuse_cancel _ _ _ _ _ _ q1009 q203 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1011 := Oom.fuse_both _ _ _ _ _ _ q1010 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1012 := Oom.fuse_pos _ _ _ _ _ _ q1011 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1008 q768
                                     have q1013 := Oom.fuse_pos _ _ _ _ _ _ q993 rfl rfl rfl true _ q1012 q804
                                     have q1014 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q328 q339)
                                     have q1015 := Oom.fuse_pos _ _ _ _ _ _ q989 rfl rfl rfl true _ q1013 q1014
                                     have q1016 := Oom.fuse_cancel _ _ _ _ _ _ q489 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1017 := Oom.fuse_both _ _ _ _ _ _ q1016 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1018 := Oom.fuse_pos _ _ _ _ _ _ q1017 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1015 q970
                                     have q1019 := Oom.fuse_both _ _ _ _ _ _ q491 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q1020 := Oom.fuse_pos _ _ _ _ _ _ q1019 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1018 q864
                                     have q1021 := Oom.fuse_both _ _ _ _ _ _ q514 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q1022 := Oom.fuse_pos _ _ _ _ _ _ q1021 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1020 q809
                                     have q1023 := Oom.fuse_cancel _ _ _ _ _ _ q902 q903 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1024 := Oom.fuse_both _ _ _ _ _ _ q1023 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1025 := Oom.fuse_neg _ _ _ _ _ _ q1024 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1022
                                     have q1026 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q921 q984 q1025)
                                     have q1027 := Oom.fuse_cancel _ _ _ _ _ _ q891 q903 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1028 := Oom.fuse_both _ _ _ _ _ _ q1027 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1029 := Oom.fuse_pos _ _ _ _ _ _ q1028 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1026
                                     have q1030 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (256 * radixExtra))
                                     have q1031 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.L radixExtra) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1032 := Oom.fuse_left _ _ _ _ _ _ q1031 (Oom.L 256) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1033 := Oom.fuse_cancel _ _ _ _ _ _ q1032 (Oom.L (256 * radixExtra)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1034 := Oom.fuse_both _ _ _ _ _ _ q1033 Oom.dotU (Int.ofNat 0) (Int.ofNat 28) (Int.negSucc 27) (@Eq.refl ℤ (Int.negSucc 27))
                                     have q1035 := Oom.fuse_cancel _ _ _ _ _ _ q75 (Oom.L radixExtra) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1036 := Oom.fuse_both _ _ _ _ _ _ q1035 Oom.dotU (Int.negSucc 19) (Int.ofNat 20) (Int.ofNat 0) rfl
                                     have q1037 := Oom.eq_le radixExtra _ (@Eq.refl ℕ (2 ^ shield 20 :))
                                     have q1038 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 20 :))
                                     have q1039 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 20)) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (shield_eq 20)))
                                     have q1040 := Oom.fuse_cancel _ _ _ _ _ _ q75 (Oom.V (shield 20)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1041 := Oom.fuse_both _ _ _ _ _ _ q1040 Oom.dotU (Int.negSucc 19) (Int.ofNat 20) (Int.ofNat 0) rfl
                                     have q1042 := Oom.fuse_pos _ _ _ _ _ _ q1041 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1039
                                     have q1043 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.V (shield 20)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1044 := Oom.fuse_cancel _ _ _ _ _ _ q1043 (Oom.L (2 ^ shield 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1045 := Oom.fuse_both _ _ _ _ _ _ q1044 Oom.dotU (Int.ofNat 0) (Int.ofNat 20) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                                     have q1046 := Oom.fuse_neg _ _ _ _ _ _ q1045 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1042
                                     have q1047 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 20)) (Oom.dot (Int.ofNat 1) (Oom.V (shield 20)) Oom.dotZ))) :) _ q1038 q1046
                                     have q1048 := Oom.fuse_cancel _ _ _ _ _ _ q75 (Oom.L (2 ^ shield 20) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1049 := Oom.fuse_both _ _ _ _ _ _ q1048 Oom.dotU (Int.negSucc 19) (Int.ofNat 20) (Int.ofNat 0) rfl
                                     have q1050 := Oom.fuse_pos _ _ _ _ _ _ q1049 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1047)
                                     have q1051 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.L (2 ^ shield 20) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1052 := Oom.fuse_cancel _ _ _ _ _ _ q1051 (Oom.L radixExtra) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1053 := Oom.fuse_both _ _ _ _ _ _ q1052 Oom.dotU (Int.ofNat 0) (Int.ofNat 20) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                                     have q1054 := Oom.fuse_neg _ _ _ _ _ _ q1053 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1050
                                     have q1055 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L radixExtra) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 20)) Oom.dotZ))) :) _
                                       (Oom.Laws.L_leRow _ _ q1037) q1054
                                     have q1056 := Oom.fuse_pos _ _ _ _ _ _ q1036 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1055)
                                     have q1057 := Oom.fuse_left _ _ _ _ _ _ q75 (Oom.L radixExtra) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1058 := Oom.fuse_cancel _ _ _ _ _ _ q1057 (Oom.L 256) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1059 := Oom.fuse_both _ _ _ _ _ _ q1058 Oom.dotU (Int.negSucc 27) (Int.ofNat 8) (Int.negSucc 19) rfl
                                     have q1060 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 256) 8 (@Eq.refl Bool true)
                                     have q1061 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 256) Oom.dotZ)) q1060
                                     have q1062 := Oom.fuse_pos _ _ _ _ _ _ q1059 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1056 q1061
                                     have q1063 := Oom.fuse_neg _ _ _ _ _ _ q1034 rfl rfl rfl false false q1062
                                     have q1064 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 29)
                                     have q1065 := Oom.fuse_cancel _ _ _ _ _ _ q1064 (Oom.L (256 * radixExtra)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1066 := Oom.fuse_both _ _ _ _ _ _ q1065 Oom.dotU (Int.negSucc 0) (Int.ofNat 28) (Int.negSucc 0) rfl
                                     have q1067 := Oom.fuse_neg _ _ _ _ _ _ q1066 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
                                     have q1068 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (256 * radixExtra)) (Oom.dot (Int.ofNat 1) (Oom.L 256) (Oom.dot (Int.ofNat 1)
                                       (Oom.L radixExtra) Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (256 * radixExtra)) Oom.dotZ))) _ (And.left q1030) q1063 q1067
                                     have q1069 := Oom.fuse_pos _ _ _ _ _ _ q914 rfl rfl rfl true _ q1029 (Oom.FM.Forward.toHolds _ _ q1068)
                                     have q1070 := Oom.fuse_neg _ _ _ _ _ _ q907 rfl rfl rfl false false q1069
                                     have q1071 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029)
                                     have q1072 := Oom.fuse_cancel _ _ _ _ _ _ q1071 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1073 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028)
                                     have q1074 := Oom.fuse_both _ _ _ _ _ _ q1072 Oom.dotU
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028) (Int.ofNat 0)
                                       (Int.negSucc 0) q1073
                                     have q1075 := Oom.fuse_pos _ _ _ _ _ _ q1074 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1002
                                     have q1076 := Oom.fuse_both _ _ _ _ _ _ q1000 Oom.dotU (Int.negSucc 28) (Int.negSucc 999999999999999999)
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028) rfl
                                     have q1077 := Oom.fuse_pos _ _ _ _ _ _ q1076 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1075 q760
                                     have q1078 := Oom.fuse_both _ _ _ _ _ _ q996 Oom.dotU (Int.negSucc 28) (Int.ofNat 0) (Int.negSucc 28) rfl
                                     have q1079 := Oom.fuse_pos _ _ _ _ _ _ q1078 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1077 q766
                                     have q1080 := Oom.fuse_both _ _ _ _ _ _ q1010 Oom.dotU (Int.negSucc 28) (Int.ofNat 0) (Int.negSucc 28) rfl
                                     have q1081 := Oom.fuse_pos _ _ _ _ _ _ q1080 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1079 q768
                                     have q1082 := Oom.fuse_both _ _ _ _ _ _ q992 Oom.dotU (Int.negSucc 28) (Int.ofNat 0) (Int.negSucc 28) rfl
                                     have q1083 := Oom.fuse_pos _ _ _ _ _ _ q1082 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1081 q804
                                     have q1084 := Oom.fuse_both _ _ _ _ _ _ q988 Oom.dotU (Int.negSucc 28) (Int.ofNat 0) (Int.negSucc 28) rfl
                                     have q1085 := Oom.fuse_pos _ _ _ _ _ _ q1084 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1083 q1014
                                     have q1086 := Oom.fuse_both _ _ _ _ _ _ q1016 Oom.dotU (Int.negSucc 28) (Int.ofNat 0) (Int.negSucc 28) rfl
                                     have q1087 := Oom.fuse_pos _ _ _ _ _ _ q1086 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1085 q970
                                     have q1088 := Oom.fuse_pos _ _ _ _ _ _ q492 rfl rfl rfl true _ q1087 q864
                                     have q1089 := Oom.fuse_pos _ _ _ _ _ _ q515 rfl rfl rfl true _ q1088 q809
                                     have q1090 := Oom.fuse_cancel _ _ _ _ _ _ q902 q877 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1091 := Oom.fuse_both _ _ _ _ _ _ q1090 Oom.dotU (Int.negSucc 0) (Int.ofNat 28) (Int.negSucc 28) (@Eq.refl ℤ (Int.negSucc 28))
                                     have q1092 := Oom.fuse_neg _ _ _ _ _ _ q1091 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1089
                                     have q1093 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q877 (Oom.dot (Int.ofNat 1) (Oom.L (256 * radixExtra)) (Oom.dot
                                       (Int.ofNat 1) q903 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q877 Oom.dotZ))) _ q898 q1070 q1092
                                     let q1096 := Oom.dot (Int.negSucc 28) Oom.dotU q587
                                     let q1097 := Oom.dot (Int.ofNat 1) (Oom.L 2) q587
                                     let q1098 := Oom.dot (Int.negSucc 28) Oom.dotU q1097
                                     have q1109 := Oom.fuse_left _ _ _ _ _ _ q618 q81 (Int.ofNat 4) (Int.ofNat 4) rfl
                                     have q1110 := Oom.fuse_left _ _ _ _ _ _ q1109 q203 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                     have q1111 := Oom.fuse_left _ _ _ _ _ _ q1110 q341 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1112 := Oom.fuse_left _ _ _ _ _ _ q1111 q425 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q1113 := Oom.fuse_left _ _ _ _ _ _ q1112 q476 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1114 := Oom.fuse_left _ _ _ _ _ _ q1113 q498 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1115 := Oom.fuse_left _ _ _ _ _ _ q1114 q534 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1116 := Oom.fuse_left _ _ _ _ _ _ q1115 q577 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1117 := Oom.fuse_cancel _ _ _ _ _ _ q1116 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1118 := Oom.fuse_both _ _ _ _ _ _ q1117 Oom.dotU (Int.negSucc 27) (Int.ofNat 1) (Int.negSucc 26) rfl
                                     have q1120 := Oom.fuse_left _ _ _ _ _ _ q487 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1121 := Oom.fuse_left _ _ _ _ _ _ q1120 q476 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1122 := Oom.fuse_left _ _ _ _ _ _ q1121 q498 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1123 := Oom.fuse_left _ _ _ _ _ _ q1122 q534 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q1124 := Oom.fuse_left _ _ _ _ _ _ q1123 q577 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1125 := Oom.fuse_cancel _ _ _ _ _ _ q1124 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1126 := Oom.fuse_both _ _ _ _ _ _ q1125 Oom.dotU (Int.negSucc 28) (Int.ofNat 1) (Int.negSucc 27) rfl
                                     have q1129 := fun (q1094 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)) → False)
                                       (q1095 : Oom.Miss true q880 → Oom.Miss true q502 → Oom.Miss true q582 → Oom.Miss true q584 → Oom.Miss true q1096 → Oom.Miss true (Oom.dot (Int.negSucc 27) Oom.dotU (Oom.dot (Int.ofNat 1)
                                       (Oom.L 2) q589)) → Oom.Miss true q1098 → False) (q1099 : Oom.Miss true q880) (q1100 : Oom.Miss true q502) (q1101 : Oom.Miss true q582) (q1102 : Oom.Miss true q584) (q1103 : Oom.Miss true q588)
                                       (q1104 : Oom.Miss true q590) => have q1106 := (fun (q1105 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ))) => q1094 q1105 :);
                                       have q1108 := (Oom.weaken true true (Int.negSucc 28) (Int.negSucc 27) q587 rfl q1103 :); have q1128 := (fun (q1107 : Oom.Holds false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0)
                                       (Oom.L 2) Oom.dotZ))) => have q1119 := (Oom.fuse_pos _ _ _ _ _ _ q1118 rfl rfl rfl true _ q1104 q1107 :); have q1127 := (Oom.fuse_pos _ _ _ _ _ _ q1126 rfl rfl rfl true _ q1103 q1107 :);
                                       (q1095 q1099 q1100 q1101 q1102 q1108 q1119 q1127 :) :); (Oom.pivot _ _ q1106 q1128 :)
                                     have q1130 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                     let q1132 := Oom.L c.r
                                     let q1133 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1132 q537)
                                     have q1145 := Oom.fuse_right _ _ _ _ _ _ q75 q26 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                     have q1146 := Oom.fuse_left _ _ _ _ _ _ q1145 q81 (Int.ofNat 4) (Int.ofNat 4) rfl
                                     have q1147 := Oom.fuse_left _ _ _ _ _ _ q1146 q203 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                     have q1148 := Oom.fuse_left _ _ _ _ _ _ q1147 q341 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1149 := Oom.fuse_left _ _ _ _ _ _ q1148 q425 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1150 := Oom.fuse_left _ _ _ _ _ _ q1149 q476 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1151 := Oom.fuse_left _ _ _ _ _ _ q1150 q498 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1152 := Oom.fuse_left _ _ _ _ _ _ q1151 q534 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1153 := Oom.fuse_left _ _ _ _ _ _ q1152 q577 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1154 := Oom.fuse_left _ _ _ _ _ _ q1153 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1155 := Oom.fuse_cancel _ _ _ _ _ _ q1154 q1132 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1156 := Oom.fuse_both _ _ _ _ _ _ q1155 Oom.dotU (Int.negSucc 27) (Int.ofNat 0) (Int.negSucc 27) rfl
                                     have q1159 := fun (q1131 : Oom.Miss false q1133 → False) (q1134 : Oom.Miss true q880 → Oom.Miss true q502 → Oom.Miss true q582 → Oom.Miss true q584 → Oom.Miss true q1096 → Oom.Miss true (Oom.dot
                                       (Int.negSucc 27) Oom.dotU (Oom.dot (Int.negSucc 0) q1132 (Oom.dot (Int.ofNat 1) (Oom.L 2) (Oom.dot (Int.ofNat 1) q577 (Oom.dot (Int.ofNat 1) q534 (Oom.dot (Int.negSucc 0) q498 (Oom.dot
                                       (Int.negSucc 0) q476 (Oom.dot (Int.ofNat 1) q425 q585)))))))) → Oom.Miss true q1098 → False) (q1135 : Oom.Miss true q880) (q1136 : Oom.Miss true q502) (q1137 : Oom.Miss true q582)
                                       (q1138 : Oom.Miss true q584) (q1139 : Oom.Miss true q1096) (q1140 : Oom.Miss true (Oom.dot (Int.negSucc 27) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 2) q589))) (q1141 : Oom.Miss true q1098) =>
                                       have q1143 := (fun (q1142 : Oom.Miss false q1133) => q1131 q1142 :); have q1158 := (fun (q1144 : Oom.Holds false q1133) =>
                                       have q1157 := (Oom.fuse_pos _ _ _ _ _ _ q1156 rfl rfl rfl true _ q1140 q1144 :); (q1134 q1135 q1136 q1137 q1138 q1139 q1157 q1141 :) :); (Oom.pivot _ _ q1143 q1158 :)
                                     have q1162 := fun (q1160 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1132 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                       (Oom.eq_bwd _ _ (Scale.r_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q1132 _ _ rfl) q1160)
                                     have q1163 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R :))
                                     have q1164 := Oom.fuse_left _ _ _ _ _ _ q148 (Oom.V c.R) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1165 := Oom.fuse_cancel _ _ _ _ _ _ q1164 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1166 := Oom.fuse_both _ _ _ _ _ _ q1165 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1167 := Oom.fuse_neg _ _ _ _ _ _ q1166 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q183
                                     have q1168 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) (Oom.dot (Int.negSucc 0) (Oom.V c.R) Oom.dotZ))) :) _ q1163 q1167
                                     have q1169 := Oom.fuse_cancel _ _ _ _ _ _ q175 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1170 := Oom.fuse_both _ _ _ _ _ _ q1169 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1171 := Oom.fuse_pos _ _ _ _ _ _ q1170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1168)
                                     have q1172 := Oom.fuse_left _ _ _ _ _ _ q148 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1173 := Oom.fuse_cancel _ _ _ _ _ _ q1172 q1132 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1174 := Oom.fuse_both _ _ _ _ _ _ q1173 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1175 := Oom.fuse_neg _ _ _ _ _ _ q1174 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1171
                                     let q1177 := Oom.L (s.src.G / c.r)
                                     let q1178 := Oom.dot (Int.negSucc 27) Oom.dotU (Oom.dot (Int.ofNat 1) q1177 q1097)
                                     have q1190 := Oom.fuse_right _ _ _ _ _ _ q75 q81 (Int.ofNat 4) (Int.ofNat 4) rfl
                                     have q1191 := Oom.fuse_right _ _ _ _ _ _ q1190 q203 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                     have q1192 := Oom.fuse_right _ _ _ _ _ _ q1191 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1193 := Oom.fuse_left _ _ _ _ _ _ q1192 q425 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1194 := Oom.fuse_right _ _ _ _ _ _ q1193 q476 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1195 := Oom.fuse_right _ _ _ _ _ _ q1194 q498 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1196 := Oom.fuse_right _ _ _ _ _ _ q1195 q534 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1197 := Oom.fuse_right _ _ _ _ _ _ q1196 q577 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1198 := Oom.fuse_right _ _ _ _ _ _ q1197 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1199 := Oom.fuse_left _ _ _ _ _ _ q1198 q1132 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1200 := Oom.fuse_cancel _ _ _ _ _ _ q1199 q1177 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1201 := Oom.fuse_both _ _ _ _ _ _ q1200 Oom.dotU (Int.ofNat 0) (Int.negSucc 27) (Int.negSucc 27) rfl
                                     have q1203 := Oom.fuse_right _ _ _ _ _ _ q1192 q476 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1204 := Oom.fuse_right _ _ _ _ _ _ q1203 q498 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1205 := Oom.fuse_right _ _ _ _ _ _ q1204 q534 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q1206 := Oom.fuse_right _ _ _ _ _ _ q1205 q577 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1207 := Oom.fuse_right _ _ _ _ _ _ q1206 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1208 := Oom.fuse_cancel _ _ _ _ _ _ q1207 q1177 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1209 := Oom.fuse_both _ _ _ _ _ _ q1208 Oom.dotU (Int.negSucc 0) (Int.negSucc 27) (Int.negSucc 28) rfl
                                     have q1212 := fun (q1176 : Oom.Miss true q880 → Oom.Miss true q502 → Oom.Miss true q582 → Oom.Miss true q584 → Oom.Miss true q1178 → Oom.Miss true q1096 → False) (q1179 : Oom.Miss false (Oom.dot
                                       (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1177 (Oom.dot (Int.negSucc 0) q1132 (Oom.dot (Int.ofNat 1) q425 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 0) q1177 Oom.dotZ)) → False) (q1180 : Oom.Miss true q880) (q1181 : Oom.Miss true q502) (q1182 : Oom.Miss true q582) (q1183 : Oom.Miss true q584) (q1184 : Oom.Miss true q1096)
                                       (q1185 : Oom.Miss true (Oom.dot (Int.negSucc 27) Oom.dotU (Oom.dot (Int.negSucc 0) q1132 (Oom.dot (Int.ofNat 1) (Oom.L 2) (Oom.dot (Int.ofNat 1) q577 (Oom.dot (Int.ofNat 1) q534 (Oom.dot
                                       (Int.negSucc 0) q498 (Oom.dot (Int.negSucc 0) q476 (Oom.dot (Int.ofNat 1) q425 q585))))))))) (q1186 : Oom.Miss true q1098) => have q1188 := (fun (q1187 : Oom.Miss true q1178) =>
                                       q1176 q1180 q1181 q1182 q1183 q1187 q1184 :); have q1211 := (fun (q1189 : Oom.Holds true q1178) => have q1202 := (Oom.fuse_pos _ _ _ _ _ _ q1201 rfl rfl rfl false _ q1185 q1189 :);
                                       have q1210 := (Oom.fuse_pos _ _ _ _ _ _ q1209 rfl rfl rfl false _ q1186 q1189 :); (q1179 q1202 q1210 :) :); (Oom.pivot _ _ q1188 q1211 :)
                                     let q1214 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (slack s)) (Oom.dot (Int.ofNat 1) q1177 Oom.dotZ))
                                     have q1225 := Oom.fuse_left _ _ _ _ _ _ q1124 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1226 := Oom.fuse_right _ _ _ _ _ _ q1225 q1177 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1227 := Oom.fuse_cancel _ _ _ _ _ _ q1226 (Oom.L (slack s)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1228 := Oom.fuse_both _ _ _ _ _ _ q1227 Oom.dotU (Int.negSucc 27) (Int.ofNat 0) (Int.negSucc 27) (@Eq.refl ℤ (Int.negSucc 27))
                                     have q1231 := fun (q1213 : Oom.Miss false q1214 → False) (q1215 : Oom.Miss true q880 → Oom.Miss true q502 → Oom.Miss true q582 → Oom.Miss true q584 → Oom.Miss true (Oom.dot (Int.negSucc 27) Oom.dotU
                                       (Oom.dot (Int.ofNat 1) (Oom.L (slack s)) q1097)) → Oom.Miss true q1096 → False) (q1216 : Oom.Miss true q880) (q1217 : Oom.Miss true q502) (q1218 : Oom.Miss true q582) (q1219 : Oom.Miss true q584)
                                       (q1220 : Oom.Miss true q1178) (q1221 : Oom.Miss true q1096) => have q1223 := (fun (q1222 : Oom.Miss false q1214) => q1213 q1222 :); have q1230 := (fun (q1224 : Oom.Holds false q1214) =>
                                       have q1229 := (Oom.fuse_pos _ _ _ _ _ _ q1228 rfl rfl rfl true _ q1220 q1224 :); (q1215 q1216 q1217 q1218 q1219 q1229 q1221 :) :); (Oom.pivot _ _ q1223 q1230 :)
                                     have q1232 := Oom.eq_le (slack s) _ (@Eq.refl ℕ (s.src.G / c.r))
                                     let q1234 := Oom.L q5
                                     let q1235 := Oom.dot (Int.negSucc 27) Oom.dotU (Oom.dot (Int.ofNat 1) q1234 q587)
                                     have q1246 := Oom.fuse_left _ _ _ _ _ _ q1206 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1247 := Oom.fuse_left _ _ _ _ _ _ q1246 (Oom.L (slack s)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1248 := Oom.fuse_cancel _ _ _ _ _ _ q1247 q1234 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1249 := Oom.fuse_both _ _ _ _ _ _ q1248 Oom.dotU (Int.ofNat 0) (Int.negSucc 27) (Int.negSucc 27) (@Eq.refl ℤ (Int.negSucc 27))
                                     have q1253 := fun (q1233 : Oom.Miss true q880 → Oom.Miss true q502 → Oom.Miss true q582 → Oom.Miss true q1235 → Oom.Miss true q584 → False) (q1236 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                                       (Oom.dot (Int.negSucc 0) q1234 (Oom.dot (Int.ofNat 1) (Oom.L (slack s)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 0) q1234 Oom.dotZ)) → False) (q1237 : Oom.Miss true q880) (q1238 : Oom.Miss true q502) (q1239 : Oom.Miss true q582) (q1240 : Oom.Miss true q584) (q1241 : Oom.Miss true (Oom.dot
                                       (Int.negSucc 27) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (slack s)) q1097))) (q1242 : Oom.Miss true q1096) => have q1244 := (fun (q1243 : Oom.Miss true q1235) => q1233 q1237 q1238 q1239 q1243 q1240 :);
                                       have q1252 := (fun (q1245 : Oom.Holds true q1235) => have q1250 := (Oom.fuse_pos _ _ _ _ _ _ q1249 rfl rfl rfl false _ q1241 q1245 :); (q1236 q1250 (@Oom.fuse_pos _ _ _ _ q1235 q1096
                                       (@Oom.fuse_both _ _ _ _ _ q587 (@Oom.fuse_cancel _ _ _ _ q587 q587 q1206 q1234 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 28))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                       (@Eq.refl Bool true) _ _ q1242 q1245) :) :); (Oom.pivot _ _ q1244 q1252 :)
                                     let q1255 := Oom.L (q5 * s.cells)
                                     let q1256 := Oom.dot (Int.negSucc 27) Oom.dotU (Oom.dot (Int.ofNat 1) q1255 q583)
                                     have q1266 := Oom.fuse_cancel _ _ _ _ _ _ q1191 q295 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1267 := Oom.fuse_right _ _ _ _ _ _ q1266 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1268 := Oom.fuse_right _ _ _ _ _ _ q1267 q476 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1269 := Oom.fuse_right _ _ _ _ _ _ q1268 q498 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1270 := Oom.fuse_right _ _ _ _ _ _ q1269 q534 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1271 := Oom.fuse_right _ _ _ _ _ _ q1270 q577 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1272 := Oom.fuse_left _ _ _ _ _ _ q1271 q1234 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1273 := Oom.fuse_cancel _ _ _ _ _ _ q1272 q1255 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1274 := Oom.fuse_both _ _ _ _ _ _ q1273 Oom.dotU (Int.ofNat 0) (Int.negSucc 27) (Int.negSucc 27) rfl
                                     have q1276 := Oom.fuse_right _ _ _ _ _ _ q1191 q295 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1277 := Oom.fuse_right _ _ _ _ _ _ q1276 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1278 := Oom.fuse_right _ _ _ _ _ _ q1277 q476 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1279 := Oom.fuse_right _ _ _ _ _ _ q1278 q498 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1280 := Oom.fuse_right _ _ _ _ _ _ q1279 q534 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1281 := Oom.fuse_right _ _ _ _ _ _ q1280 q577 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1282 := Oom.fuse_cancel _ _ _ _ _ _ q1281 q1255 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1283 := Oom.fuse_both _ _ _ _ _ _ q1282 Oom.dotU (Int.negSucc 0) (Int.negSucc 27) (Int.negSucc 28) rfl
                                     have q1286 := fun (q1254 : Oom.Miss true q880 → Oom.Miss true q502 → Oom.Miss true q1256 → Oom.Miss true q582 → False) (q1257 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 0) q1255 (Oom.dot (Int.ofNat 1) q1234 (Oom.dot (Int.ofNat 1) q295 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1255 Oom.dotZ)) → False)
                                       (q1258 : Oom.Miss true q880) (q1259 : Oom.Miss true q502) (q1260 : Oom.Miss true q582) (q1261 : Oom.Miss true q1235) (q1262 : Oom.Miss true q584) => have q1264 := (fun (q1263 : Oom.Miss true q1256) =>
                                       q1254 q1258 q1259 q1263 q1260 :); have q1285 := (fun (q1265 : Oom.Holds true q1256) => have q1275 := (Oom.fuse_pos _ _ _ _ _ _ q1274 rfl rfl rfl false _ q1261 q1265 :);
                                       have q1284 := (Oom.fuse_pos _ _ _ _ _ _ q1283 rfl rfl rfl false _ q1262 q1265 :); (q1257 q1275 q1284 :) :); (Oom.pivot _ _ q1264 q1285 :)
                                     let q1288 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.k) (Oom.dot (Int.ofNat 1) q534 Oom.dotZ))
                                     have q1297 := Oom.fuse_right _ _ _ _ _ _ q911 q534 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1298 := Oom.fuse_left _ _ _ _ _ _ q1297 q577 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1299 := Oom.fuse_left _ _ _ _ _ _ q1298 q1255 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q1300 := Oom.fuse_cancel _ _ _ _ _ _ q1299 (Oom.L c.k) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1301 := Oom.fuse_both _ _ _ _ _ _ q1300 Oom.dotU (Int.negSucc 27) (Int.ofNat 0) (Int.negSucc 27) rfl
                                     have q1304 := fun (q1287 : Oom.Miss false q1288 → False) (q1289 : Oom.Miss true q880 → Oom.Miss true q502 → Oom.Miss true (Oom.dot (Int.negSucc 27) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.k) (Oom.dot
                                       (Int.ofNat 1) q1255 q581))) → Oom.Miss true q582 → False) (q1290 : Oom.Miss true q880) (q1291 : Oom.Miss true q502) (q1292 : Oom.Miss true q1256) (q1293 : Oom.Miss true q582) => have q1295 := (fun
                                       (q1294 : Oom.Miss false q1288) => q1287 q1294 :); have q1303 := (fun (q1296 : Oom.Holds false q1288) => have q1302 := (Oom.fuse_pos _ _ _ _ _ _ q1301 rfl rfl rfl true _ q1292 q1296 :);
                                       (q1289 q1290 q1291 q1302 q1293 :) :); (Oom.pivot _ _ q1295 q1303 :)
                                     let q1306 := Oom.L q6
                                     let q1307 := Oom.dot (Int.negSucc 27) Oom.dotU (Oom.dot (Int.ofNat 1) q1306 q581)
                                     have q1316 := Oom.fuse_right _ _ _ _ _ _ q1279 q577 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1317 := Oom.fuse_left _ _ _ _ _ _ q1316 q1255 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1318 := Oom.fuse_left _ _ _ _ _ _ q1317 (Oom.L c.k) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1319 := Oom.fuse_cancel _ _ _ _ _ _ q1318 q1306 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1320 := Oom.fuse_both _ _ _ _ _ _ q1319 Oom.dotU (Int.ofNat 0) (Int.negSucc 27) (Int.negSucc 27) rfl
                                     have q1324 := fun (q1305 : Oom.Miss true q880 → Oom.Miss true q1307 → Oom.Miss true q502 → False) (q1308 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1306 (Oom.dot
                                       (Int.ofNat 1) (Oom.L c.k) (Oom.dot (Int.ofNat 1) q1255 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1306 Oom.dotZ)) → False) (q1309 : Oom.Miss true q880)
                                       (q1310 : Oom.Miss true q502) (q1311 : Oom.Miss true (Oom.dot (Int.negSucc 27) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.k) (Oom.dot (Int.ofNat 1) q1255 q581)))) (q1312 : Oom.Miss true q582) =>
                                       have q1314 := (fun (q1313 : Oom.Miss true q1307) => q1305 q1309 q1313 q1310 :); have q1323 := (fun (q1315 : Oom.Holds true q1307) =>
                                       have q1321 := (Oom.fuse_pos _ _ _ _ _ _ q1320 rfl rfl rfl false _ q1311 q1315 :); (q1308 q1321 (@Oom.fuse_pos _ _ _ _ q1307 q582 (@Oom.fuse_both _ _ _ _ _ q581
                                       (@Oom.fuse_cancel _ _ _ _ q581 q581 q1316 q1306 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 28))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                       (@Eq.refl Bool true) _ _ q1312 q1315) :) :); (Oom.pivot _ _ q1314 q1323 :)
                                     let q1326 := Oom.dot (Int.negSucc 27) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q8) q501)
                                     have q1334 := Oom.fuse_left _ _ _ _ _ _ q1279 q577 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1335 := Oom.fuse_left _ _ _ _ _ _ q1334 q1306 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1336 := Oom.fuse_cancel _ _ _ _ _ _ q1335 (Oom.L q8) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1337 := Oom.fuse_both _ _ _ _ _ _ q1336 Oom.dotU (Int.ofNat 0) (Int.negSucc 27) (Int.negSucc 27) (@Eq.refl ℤ (Int.negSucc 27))
                                     have q1341 := fun (q1325 : Oom.Miss true q880 → Oom.Miss true q1326 → False) (q1327 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q8) (Oom.dot (Int.ofNat 1) q1306
                                       (Oom.dot (Int.ofNat 1) q577 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q8) Oom.dotZ)) → False) (q1328 : Oom.Miss true q880)
                                       (q1329 : Oom.Miss true q1307) (q1330 : Oom.Miss true q502) => have q1332 := (fun (q1331 : Oom.Miss true q1326) => q1325 q1328 q1331 :); have q1340 := (fun (q1333 : Oom.Holds true q1326) =>
                                       have q1338 := (Oom.fuse_pos _ _ _ _ _ _ q1337 rfl rfl rfl false _ q1329 q1333 :); (q1327 q1338 (@Oom.fuse_pos _ _ _ _ q1326 q502 (@Oom.fuse_both _ _ _ _ _ q501
                                       (@Oom.fuse_cancel _ _ _ _ q501 q501 q1279 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 28))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1330 q1333) :) :);
                                       (Oom.pivot _ _ q1332 q1340 :)
                                     let q1343 := Oom.L q9
                                     let q1344 := Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot (Int.ofNat 1) q1343 q501)
                                     have q1350 := Oom.fuse_left _ _ _ _ _ _ q1279 q877 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1351 := Oom.fuse_cancel _ _ _ _ _ _ q1350 q1343 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1352 := Oom.fuse_both _ _ _ _ _ _ q1351 Oom.dotU (Int.ofNat 1) (Int.negSucc 28) (Int.negSucc 27) (@Eq.refl ℤ (Int.negSucc 27))
                                     have q1354 := Oom.fuse_left _ _ _ _ _ _ q1279 (Oom.L q8) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1355 := Oom.fuse_cancel _ _ _ _ _ _ q1354 q1343 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1356 := Oom.fuse_both _ _ _ _ _ _ q1355 Oom.dotU (Int.ofNat 1) (Int.negSucc 28) (Int.negSucc 27) (@Eq.refl ℤ (Int.negSucc 27))
                                     have q1360 := fun (q1342 : Oom.Miss true q1344 → False) (q1345 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1343 (Oom.dot (Int.ofNat 1) q877 Oom.dotZ))) → Oom.Miss false
                                       (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1343 (Oom.dot (Int.ofNat 1) (Oom.L q8) Oom.dotZ))) → False) (q1346 : Oom.Miss true q880) (q1347 : Oom.Miss true q1326) => have q1358 := (fun
                                       (q1349 : Oom.Holds true q1344) => have q1353 := (Oom.fuse_pos _ _ _ _ _ _ q1352 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1346 q1349 :);
                                       have q1357 := (Oom.fuse_pos _ _ _ _ _ _ q1356 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1347 q1349 :); (q1345 q1353 q1357 :) :);
                                       (Oom.pivot _ _ (fun (q1348 : Oom.Miss true q1344) => q1342 q1348) q1358 :)
                                     let q1362 := Oom.L q3
                                     have q1365 := Oom.fuse_right _ _ _ _ _ _ q69 q81 (Int.ofNat 4) (Int.negSucc 3) rfl
                                     have q1366 := Oom.fuse_right _ _ _ _ _ _ q1365 q203 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                     have q1367 := Oom.fuse_right _ _ _ _ _ _ q1366 q295 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1368 := Oom.fuse_right _ _ _ _ _ _ q1367 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1369 := Oom.fuse_right _ _ _ _ _ _ q1368 q476 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1370 := Oom.fuse_right _ _ _ _ _ _ q1369 q498 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1371 := Oom.fuse_left _ _ _ _ _ _ q1370 q1362 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1372 := Oom.fuse_cancel _ _ _ _ _ _ q1371 q1343 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1373 := Oom.fuse_both _ _ _ _ _ _ q1372 Oom.dotU (Int.ofNat 0) (Int.negSucc 28) (Int.ofNat 29) rfl
                                     have q1374 := Oom.fuse_cancel _ _ _ _ _ _ q75 q81 (Int.negSucc 3) (Int.ofNat 4) rfl
                                     have q1375 := Oom.fuse_cancel _ _ _ _ _ _ q1374 q203 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                     have q1376 := Oom.fuse_cancel _ _ _ _ _ _ q1375 q295 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1377 := Oom.fuse_cancel _ _ _ _ _ _ q1376 q341 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1378 := Oom.fuse_cancel _ _ _ _ _ _ q1377 q476 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1379 := Oom.fuse_cancel _ _ _ _ _ _ q1378 q498 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1380 := Oom.fuse_cancel _ _ _ _ _ _ q1379 q1362 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1381 := Oom.fuse_both _ _ _ _ _ _ q1380 Oom.dotU (Int.ofNat 29) (Int.negSucc 28) (Int.ofNat 0) rfl
                                     have q1382 := Oom.fuse_left _ _ _ _ _ _ q1370 q903 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1383 := Oom.fuse_left _ _ _ _ _ _ q1382 (Oom.L (512 * radixExtra)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1384 := Oom.fuse_cancel _ _ _ _ _ _ q1383 q1362 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1385 := Oom.fuse_both _ _ _ _ _ _ q1384 Oom.dotU (Int.ofNat 0) (Int.negSucc 28) (Int.ofNat 29) (@Eq.refl ℤ (Int.ofNat 29))
                                     have q1386 := Oom.fuse_left _ _ _ _ _ _ q75 q81 (Int.negSucc 3) (Int.negSucc 3) rfl
                                     have q1387 := Oom.fuse_left _ _ _ _ _ _ q1386 q203 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                                     have q1388 := Oom.fuse_left _ _ _ _ _ _ q1387 q295 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1389 := Oom.fuse_left _ _ _ _ _ _ q1388 q341 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1390 := Oom.fuse_left _ _ _ _ _ _ q1389 q476 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1391 := Oom.fuse_left _ _ _ _ _ _ q1390 q498 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1392 := Oom.fuse_left _ _ _ _ _ _ q1391 q903 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1393 := Oom.fuse_cancel _ _ _ _ _ _ q1392 (Oom.L (512 * radixExtra)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1394 := Oom.fuse_both _ _ _ _ _ _ q1393 Oom.dotU (Int.ofNat 29) (Int.negSucc 28) (Int.ofNat 0) rfl
                                     have q1399 := fun (q1395 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q903 (Oom.dot (Int.negSucc 0) q916 q347)))) (q1396 : Oom.Miss false (Oom.dot
                                       (Int.negSucc 0) Oom.dotU q347)) (q1397 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q916 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                       (@Oom.Order.ins _ q903 _ _ _ (@Oom.Order.step _ _ q295 q916 _ q347 rfl) rfl) q1395) q1396 q1397
                                     have q1400 := Oom.fuse_cancel _ _ _ _ _ _ q1366 q295 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1401 := Oom.fuse_right _ _ _ _ _ _ q1400 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1402 := Oom.fuse_right _ _ _ _ _ _ q1401 q476 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q1403 := Oom.fuse_right _ _ _ _ _ _ q1402 q498 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q1404 := Oom.fuse_left _ _ _ _ _ _ q1403 q916 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1405 := Oom.fuse_cancel _ _ _ _ _ _ q1404 q903 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1406 := Oom.fuse_both _ _ _ _ _ _ q1405 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q1407 := Oom.fuse_cancel _ _ _ _ _ _ q1375 q341 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1408 := Oom.fuse_cancel _ _ _ _ _ _ q1407 q476 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1409 := Oom.fuse_cancel _ _ _ _ _ _ q1408 q498 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1410 := Oom.fuse_cancel _ _ _ _ _ _ q1409 q916 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1411 := Oom.fuse_both _ _ _ _ _ _ q1410 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q1413 := Oom.eq_le _ (Level.volume s.src) (@Eq.refl ℕ (s.src.G * q7))
                                     have q1415 := fun (q1412 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q916 q944))) => Oom.Laws.L_leRow _ _ q1413 (@Oom.Order.restore _ _ _ _
                                       (@Oom.Order.step _ _ q935 q916 _ q944 rfl) q1412)
                                     have q1416 := Oom.fuse_right _ _ _ _ _ _ q1366 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1417 := Oom.fuse_right _ _ _ _ _ _ q1416 q476 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1418 := Oom.fuse_right _ _ _ _ _ _ q1417 q498 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q1419 := Oom.fuse_left _ _ _ _ _ _ q1418 q935 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1420 := Oom.fuse_cancel _ _ _ _ _ _ q1419 q916 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1421 := Oom.fuse_both _ _ _ _ _ _ q1420 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q1426 := fun (q1422 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q935 (Oom.dot (Int.negSucc 0) q577 (Oom.dot (Int.negSucc 0) q425 Oom.dotZ))))) (q1423 : Oom.Miss false
                                       (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q425 Oom.dotZ))) (q1424 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q577 Oom.dotZ))) =>
                                       Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q935 _ _ _ (@Oom.Order.step _ _ q425 q577 _ _ rfl) rfl) q1422) q1423 q1424
                                     have q1427 := Oom.fuse_left _ _ _ _ _ _ q1416 q425 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1428 := Oom.fuse_right _ _ _ _ _ _ q1427 q476 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q1429 := Oom.fuse_right _ _ _ _ _ _ q1428 q498 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q1430 := Oom.fuse_left _ _ _ _ _ _ q1429 q577 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1431 := Oom.fuse_cancel _ _ _ _ _ _ q1430 q935 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1432 := Oom.fuse_both _ _ _ _ _ _ q1431 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q1433 := Oom.fuse_left _ _ _ _ _ _ q1375 q341 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1434 := Oom.fuse_left _ _ _ _ _ _ q1433 q425 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1435 := Oom.fuse_cancel _ _ _ _ _ _ q1434 q476 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1436 := Oom.fuse_cancel _ _ _ _ _ _ q1435 q498 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1437 := Oom.fuse_cancel _ _ _ _ _ _ q1436 q577 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1438 := Oom.fuse_both _ _ _ _ _ _ q1437 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q1440 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Level.G_pow c s.src))
                                     have q1442 := fun (q1439 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q425 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ s.src.GBits)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ q1440
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q425 _ _ rfl) q1439)
                                     have q1443 := Oom.fuse_right _ _ _ _ _ _ q69 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1444 := Oom.fuse_left _ _ _ _ _ _ q1443 (Oom.L (2 ^ s.src.GBits) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1445 := Oom.fuse_cancel _ _ _ _ _ _ q1444 q425 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1446 := Oom.fuse_both _ _ _ _ _ _ q1445 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1447 := Oom.fuse_cancel _ _ _ _ _ _ q75 q341 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1448 := Oom.fuse_cancel _ _ _ _ _ _ q1447 (Oom.L (2 ^ s.src.GBits) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1449 := Oom.fuse_both _ _ _ _ _ _ q1448 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1450 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ s.src.GBits :))
                                     have q1451 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ s.src.GBits)) (Oom.dot (Int.negSucc 0) q341 Oom.dotZ)) :) q1450
                                     have q1452 := Oom.fuse_pos _ _ _ _ _ _ q1449 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1451
                                     have q1453 := Oom.fuse_neg _ _ _ _ _ _ q1446 rfl rfl rfl false false q1452
                                     have q1454 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1442 q1453)
                                     have q1455 := Oom.fuse_cancel _ _ _ _ _ _ q1447 q425 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1456 := Oom.fuse_both _ _ _ _ _ _ q1455 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1457 := Oom.fuse_pos _ _ _ _ _ _ q1456 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1454
                                     have q1460 := fun (q1458 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q577 q649))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ q7 (@Eq.refl ℕ (s.src.t * c.P)))
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q637 q577 _ q649 rfl) q1458)
                                     have q1461 := Oom.fuse_right _ _ _ _ _ _ q1366 q476 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1462 := Oom.fuse_right _ _ _ _ _ _ q1461 q498 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1463 := Oom.fuse_left _ _ _ _ _ _ q1462 q637 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1464 := Oom.fuse_cancel _ _ _ _ _ _ q1463 q577 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1465 := Oom.fuse_both _ _ _ _ _ _ q1464 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q1466 := Oom.fuse_cancel _ _ _ _ _ _ q1375 q476 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1467 := Oom.fuse_cancel _ _ _ _ _ _ q1466 q498 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1468 := Oom.fuse_cancel _ _ _ _ _ _ q1467 q637 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1469 := Oom.fuse_both _ _ _ _ _ _ q1468 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1474 := fun (q1470 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q637 (Oom.dot (Int.negSucc 0) q646 (Oom.dot (Int.negSucc 0) q647 Oom.dotZ))))) (q1471 : Oom.Miss false
                                       (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q647 Oom.dotZ))) (q1472 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q646 Oom.dotZ))) =>
                                       Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q637 _ _ _ (@Oom.Order.step _ _ q647 q646 _ _ rfl) rfl) q1470) q1471 q1472
                                     have q1475 := Oom.fuse_left _ _ _ _ _ _ q1461 q647 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1476 := Oom.fuse_right _ _ _ _ _ _ q1475 q498 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q1477 := Oom.fuse_left _ _ _ _ _ _ q1476 q646 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1478 := Oom.fuse_cancel _ _ _ _ _ _ q1477 q637 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1479 := Oom.fuse_both _ _ _ _ _ _ q1478 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q1480 := Oom.fuse_left _ _ _ _ _ _ q1375 q476 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1481 := Oom.fuse_left _ _ _ _ _ _ q1480 q647 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1482 := Oom.fuse_cancel _ _ _ _ _ _ q1481 q498 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1483 := Oom.fuse_cancel _ _ _ _ _ _ q1482 q646 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1484 := Oom.fuse_both _ _ _ _ _ _ q1483 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q1486 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Level.t_pow c s.src))
                                     have q1488 := fun (q1485 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q647 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ s.src.tBits)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ q1486
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q647 _ _ rfl) q1485)
                                     have q1489 := Oom.fuse_right _ _ _ _ _ _ q69 q476 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1490 := Oom.fuse_left _ _ _ _ _ _ q1489 (Oom.L (2 ^ s.src.tBits) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1491 := Oom.fuse_cancel _ _ _ _ _ _ q1490 q647 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1492 := Oom.fuse_both _ _ _ _ _ _ q1491 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1493 := Oom.fuse_cancel _ _ _ _ _ _ q75 q476 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1494 := Oom.fuse_cancel _ _ _ _ _ _ q1493 (Oom.L (2 ^ s.src.tBits) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1495 := Oom.fuse_both _ _ _ _ _ _ q1494 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1496 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ s.src.tBits :))
                                     have q1497 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ s.src.tBits)) (Oom.dot (Int.negSucc 0) q476 Oom.dotZ)) :) q1496
                                     have q1498 := Oom.fuse_pos _ _ _ _ _ _ q1495 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1497
                                     have q1499 := Oom.fuse_neg _ _ _ _ _ _ q1492 rfl rfl rfl false false q1498
                                     have q1500 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1488 q1499)
                                     have q1501 := Oom.fuse_cancel _ _ _ _ _ _ q1493 q647 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1502 := Oom.fuse_both _ _ _ _ _ _ q1501 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1503 := Oom.fuse_pos _ _ _ _ _ _ q1502 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1500
                                     have q1506 := fun (q1504 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q646 q689))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@Scale.P_eq c)))
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q681 q646 _ q689 rfl) q1504)
                                     have q1507 := Oom.fuse_right _ _ _ _ _ _ q1366 q498 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1508 := Oom.fuse_left _ _ _ _ _ _ q1507 q681 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1509 := Oom.fuse_cancel _ _ _ _ _ _ q1508 q646 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1510 := Oom.fuse_both _ _ _ _ _ _ q1509 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     let q1513 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q686 Oom.dotZ)
                                     have q1514 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                     have q1515 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q1514)
                                     have q1516 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q1515)
                                     have q1517 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q1514)
                                     have q1519 := fun (q1511 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q681 (Oom.dot (Int.ofNat 1) q686 q708)))) (q1512 : Oom.Miss false q1513) => Oom.Laws.L_div_exact _ _ _ rfl
                                       (Binary.mul (Binary.pow c.h q1514) q1516) (Binary.pow 4 q1517) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q681 _ _ _ (@Oom.Order.step _ _ q687 q686 _ q708 rfl) rfl) q1511) q1512
                                     have q1520 := Oom.fuse_left _ _ _ _ _ _ q1507 q687 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1521 := Oom.fuse_left _ _ _ _ _ _ q1520 q686 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q1522 := Oom.fuse_cancel _ _ _ _ _ _ q1521 q681 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1523 := Oom.fuse_both _ _ _ _ _ _ q1522 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1524 := Oom.fuse_left _ _ _ _ _ _ q1374 q203 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                                     have q1525 := Oom.fuse_left _ _ _ _ _ _ q1524 q498 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1526 := Oom.fuse_left _ _ _ _ _ _ q1525 q687 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1527 := Oom.fuse_cancel _ _ _ _ _ _ q1526 q686 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1528 := Oom.fuse_both _ _ _ _ _ _ q1527 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q1529 := Oom.fuse_cancel _ _ _ _ _ _ q75 q203 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                     have q1530 := Oom.fuse_cancel _ _ _ _ _ _ q1529 q498 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1531 := Oom.fuse_cancel _ _ _ _ _ _ q1530 q687 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1532 := Oom.fuse_both _ _ _ _ _ _ q1531 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     let q1534 := Oom.dot (Int.negSucc 0) (Oom.L q680) Oom.dotZ
                                     have q1538 := fun (q1533 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q687 (Oom.dot (Int.negSucc 0) q706 q1534)))) (q1535 : Oom.Miss false (Oom.dot
                                       (Int.negSucc 0) Oom.dotU q1534)) (q1536 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q706 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                       (@Oom.Order.ins _ q687 _ _ _ (@Oom.Order.step _ _ _ q706 _ q1534 rfl) rfl) q1533) q1535 q1536
                                     have q1539 := Oom.fuse_right _ _ _ _ _ _ q69 q203 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                     have q1540 := Oom.fuse_right _ _ _ _ _ _ q1539 q498 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1541 := Oom.fuse_left _ _ _ _ _ _ q1540 (Oom.L q680) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1542 := Oom.fuse_left _ _ _ _ _ _ q1541 q706 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1543 := Oom.fuse_cancel _ _ _ _ _ _ q1542 q687 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1544 := Oom.fuse_both _ _ _ _ _ _ q1543 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q1545 := Oom.fuse_left _ _ _ _ _ _ q1529 q498 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1546 := Oom.fuse_left _ _ _ _ _ _ q1545 (Oom.L q680) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1547 := Oom.fuse_cancel _ _ _ _ _ _ q1546 q706 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1548 := Oom.fuse_both _ _ _ _ _ _ q1547 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1549 := Oom.fuse_cancel _ _ _ _ _ _ q75 q498 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1550 := Oom.fuse_cancel _ _ _ _ _ _ q1549 (Oom.L q680) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1551 := Oom.fuse_both _ _ _ _ _ _ q1550 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q1552 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q680) (Oom.dot (Int.negSucc 0) q498 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q680))
                                     have q1553 := Oom.fuse_pos _ _ _ _ _ _ q1551 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1552
                                     have q1556 := fun (q1554 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q706 q773))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.h_eq c)))
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q732 q706 _ q773 rfl) q1554)
                                     have q1557 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                     have q1558 := Oom.fuse_right _ _ _ _ _ _ q729 q203 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                     have q1559 := Oom.fuse_left _ _ _ _ _ _ q1558 (Oom.L c.p) (Int.negSucc 9999) (Int.negSucc 0) rfl
                                     have q1560 := Oom.fuse_cancel _ _ _ _ _ _ q1559 q732 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1561 := Oom.fuse_both _ _ _ _ _ _ q1560 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1564 := fun (q1562 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                       (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q1562)
                                     have q1565 := Oom.fuse_right _ _ _ _ _ _ q69 q203 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1566 := Oom.fuse_left _ _ _ _ _ _ q1565 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1567 := Oom.fuse_cancel _ _ _ _ _ _ q1566 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1568 := Oom.fuse_both _ _ _ _ _ _ q1567 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1569 := Oom.fuse_cancel _ _ _ _ _ _ q75 q203 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1570 := Oom.fuse_cancel _ _ _ _ _ _ q1569 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1571 := Oom.fuse_both _ _ _ _ _ _ q1570 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q1572 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                                     have q1573 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q203 Oom.dotZ)) :) q1572
                                     have q1574 := Oom.fuse_pos _ _ _ _ _ _ q1571 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1573
                                     have q1575 := Oom.fuse_neg _ _ _ _ _ _ q1568 rfl rfl rfl false false q1574
                                     have q1576 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1564 q1575)
                                     have q1577 := Oom.fuse_cancel _ _ _ _ _ _ q1569 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1578 := Oom.fuse_both _ _ _ _ _ _ q1577 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q1579 := Oom.fuse_pos _ _ _ _ _ _ q1578 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1576
                                     have q1580 := Oom.fuse_neg _ _ _ _ _ _ q1561 rfl rfl rfl false false q1579
                                     have q1581 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q732 (Oom.dot (Int.negSucc 9999) (Oom.L c.p) Oom.dotZ)))) _ q1557 q1580
                                     have q1582 := Oom.fuse_cancel _ _ _ _ _ _ q1529 q732 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1583 := Oom.fuse_both _ _ _ _ _ _ q1582 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q1584 := Oom.fuse_pos _ _ _ _ _ _ q1583 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1581)
                                     have q1585 := Oom.fuse_left _ _ _ _ _ _ q1539 q732 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1586 := Oom.fuse_cancel _ _ _ _ _ _ q1585 q706 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1587 := Oom.fuse_both _ _ _ _ _ _ q1586 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1588 := Oom.fuse_neg _ _ _ _ _ _ q1587 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1584
                                     have q1589 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1556 q1588)
                                     have q1590 := Oom.fuse_pos _ _ _ _ _ _ q1548 rfl rfl rfl true _ q1553 q1589
                                     have q1591 := Oom.fuse_neg _ _ _ _ _ _ q1544 rfl rfl rfl false false q1590
                                     have q1592 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                     have q1593 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                     have q1594 := Oom.fuse_right _ _ _ _ _ _ q1592 q81 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q1593
                                     have q1595 := Oom.fuse_cancel _ _ _ _ _ _ q1594 q203 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1596 := Oom.fuse_both _ _ _ _ _ _ q1595 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1597 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                     have q1598 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                     have q1599 := Oom.fuse_right _ _ _ _ _ _ q1597 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q1598
                                     have q1600 := Oom.fuse_cancel _ _ _ _ _ _ q1599 q81 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1601 := Oom.fuse_both _ _ _ _ _ _ q1600 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1602 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                     have q1603 := Oom.fuse_cancel _ _ _ _ _ _ q1602 q26
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1604 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q1605 := Oom.fuse_both _ _ _ _ _ _ q1603 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1604
                                     have q1606 := Oom.fuse_pos _ _ _ _ _ _ q1605 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q760
                                     have q1607 := Oom.fuse_pos _ _ _ _ _ _ q1601 rfl rfl rfl false _ q1606 q766
                                     have q1608 := Oom.fuse_pos _ _ _ _ _ _ q1596 rfl rfl rfl false _ q1607 q768
                                     have q1609 := Oom.fuse_right _ _ _ _ _ _ q248 q203 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                     have q1610 := Oom.fuse_cancel _ _ _ _ _ _ q1609 q238 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1611 := Oom.fuse_both _ _ _ _ _ _ q1610 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1612 := Oom.fuse_pos _ _ _ _ _ _ q1611 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1608 q804
                                     have q1613 := Oom.fuse_right _ _ _ _ _ _ q75 q238 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                     have q1614 := Oom.fuse_cancel _ _ _ _ _ _ q1613 q498 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1615 := Oom.fuse_both _ _ _ _ _ _ q1614 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1616 := Oom.fuse_pos _ _ _ _ _ _ q1615 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1612 q809
                                     have q1617 := Oom.fuse_right _ _ _ _ _ _ q75 q498 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1618 := Oom.fuse_cancel _ _ _ _ _ _ q1617 (Oom.L q680) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1619 := Oom.fuse_both _ _ _ _ _ _ q1618 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q1620 := Oom.fuse_pos _ _ _ _ _ _ q1619 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1616 q1552
                                     let q1621 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q687 (Oom.dot (Int.negSucc 0) q498 (Oom.dot (Int.negSucc 9999) q203 Oom.dotZ)))
                                     have q1622 := Oom.FM.Forward.constImp (Oom.Miss false q1621) _ q1620
                                     have q1623 := Oom.fuse_right _ _ _ _ _ _ q75 q203 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                     have q1624 := Oom.fuse_cancel _ _ _ _ _ _ q1623 q706 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1625 := Oom.fuse_both _ _ _ _ _ _ q1624 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q1626 := Oom.fuse_pos _ _ _ _ _ _ q764 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q760
                                     have q1627 := Oom.fuse_pos _ _ _ _ _ _ q759 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1626 q766
                                     have q1628 := Oom.fuse_pos _ _ _ _ _ _ q755 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1627 q768
                                     have q1629 := Oom.fuse_pos _ _ _ _ _ _ q1625 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1628 q1589
                                     have q1630 := Oom.FM.Forward.constImp (Oom.Miss false q1621) _ q1629
                                     have q1631 := Oom.FM.Forward.lift3 _ _ _ _ q1538 q1591 q1622 q1630
                                     have q1632 := Oom.fuse_pos _ _ _ _ _ _ q1532 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1631)
                                     have q1633 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                     have q1634 := Oom.fuse_right _ _ _ _ _ _ q817 q81 (Int.ofNat 4) (Int.negSucc 0) rfl
                                     have q1635 := Oom.fuse_left _ _ _ _ _ _ q1634 q400 (Int.ofNat 4) (Int.ofNat 1) rfl
                                     have q1636 := Oom.fuse_cancel _ _ _ _ _ _ q1635 q686 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1637 := Oom.fuse_both _ _ _ _ _ _ q1636 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1638 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                                     have q1639 := Oom.fuse_right _ _ _ _ _ _ q69 q81 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1640 := Oom.fuse_left _ _ _ _ _ _ q1639 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1641 := Oom.fuse_cancel _ _ _ _ _ _ q1640 q400 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1642 := Oom.fuse_both _ _ _ _ _ _ q1641 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1643 := Oom.fuse_cancel _ _ _ _ _ _ q75 q81 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1644 := Oom.fuse_cancel _ _ _ _ _ _ q1643 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1645 := Oom.fuse_both _ _ _ _ _ _ q1644 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q1646 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
                                     have q1647 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) (Oom.dot (Int.ofNat 1) q81 Oom.dotZ)) :) q1646
                                     have q1648 := Oom.fuse_pos _ _ _ _ _ _ q1645 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1647
                                     have q1649 := Oom.fuse_neg _ _ _ _ _ _ q1642 rfl rfl rfl false false q1648
                                     have q1650 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q400 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) Oom.dotZ))) :) _ q1638 q1649
                                     have q1651 := Oom.fuse_cancel _ _ _ _ _ _ q1643 q400 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1652 := Oom.fuse_both _ _ _ _ _ _ q1651 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q1653 := Oom.fuse_pos _ _ _ _ _ _ q1652 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1650)
                                     have q1654 := Oom.fuse_neg _ _ _ _ _ _ q1637 rfl rfl rfl false false q1653
                                     have q1655 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
                                     have q1656 := Oom.fuse_right _ _ _ _ _ _ q1655 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                     have q1657 := Oom.fuse_cancel _ _ _ _ _ _ q1656 q81 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1658 := Oom.fuse_both _ _ _ _ _ _ q1657 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1659 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000)
                                       (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                     have q1660 := Oom.fuse_cancel _ _ _ _ _ _ q1659 q26 (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1661 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q1662 := Oom.fuse_both _ _ _ _ _ _ q1660 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1661
                                     have q1663 := Oom.fuse_pos _ _ _ _ _ _ q1662 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q760
                                     have q1664 := Oom.fuse_pos _ _ _ _ _ _ q1658 rfl rfl rfl true _ q1663 q766
                                     have q1665 := Oom.fuse_cancel _ _ _ _ _ _ q1365 q686 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1666 := Oom.fuse_both _ _ _ _ _ _ q1665 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q1667 := Oom.fuse_neg _ _ _ _ _ _ q1666 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1664
                                     have q1668 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q686 (Oom.dot (Int.ofNat 4) q400 Oom.dotZ)))) (Oom.Miss false q1513) _ q1633 q1654 q1667
                                     have q1669 := Oom.fuse_pos _ _ _ _ _ _ q1528 rfl rfl rfl true _ q1632 (Oom.FM.Forward.toHolds _ _ q1668)
                                     have q1670 := Oom.fuse_neg _ _ _ _ _ _ q1523 rfl rfl rfl false false q1669
                                     have q1671 := Oom.fuse_right _ _ _ _ _ _ q75 q81 (Int.negSucc 3) (Int.negSucc 3) rfl
                                     have q1672 := Oom.fuse_cancel _ _ _ _ _ _ q1671 q686 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1673 := Oom.fuse_both _ _ _ _ _ _ q1672 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q1674 := Oom.fuse_pos _ _ _ _ _ _ q1662 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q760
                                     have q1675 := Oom.fuse_pos _ _ _ _ _ _ q1658 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1674 q766
                                     have q1676 := Oom.fuse_pos _ _ _ _ _ _ q1673 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1675 (Oom.FM.Forward.toHolds _ _ q823)
                                     have q1677 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q681 (Oom.dot (Int.negSucc 0) q498 q344)))) _ q1676
                                     have q1678 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1519 q1670 q1677)
                                     have q1679 := Oom.fuse_cancel _ _ _ _ _ _ q1375 q498 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1680 := Oom.fuse_cancel _ _ _ _ _ _ q1679 q681 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1681 := Oom.fuse_both _ _ _ _ _ _ q1680 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1682 := Oom.fuse_pos _ _ _ _ _ _ q1681 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1678
                                     have q1683 := Oom.fuse_neg _ _ _ _ _ _ q1510 rfl rfl rfl false false q1682
                                     have q1684 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1506 q1683)
                                     have q1685 := Oom.fuse_pos _ _ _ _ _ _ q1484 rfl rfl rfl true _ q1503 q1684
                                     have q1686 := Oom.fuse_neg _ _ _ _ _ _ q1479 rfl rfl rfl false false q1685
                                     have q1687 := Oom.fuse_right _ _ _ _ _ _ q75 q476 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1688 := Oom.fuse_cancel _ _ _ _ _ _ q1687 q647 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1689 := Oom.fuse_both _ _ _ _ _ _ q1688 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1690 := Oom.fuse_both _ _ _ _ _ _ q668 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q1691 := Oom.fuse_pos _ _ _ _ _ _ q1690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q864
                                     have q1692 := Oom.fuse_pos _ _ _ _ _ _ q1689 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1691 q1500
                                     let q1693 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q637 (Oom.dot (Int.negSucc 0) q498 (Oom.dot (Int.negSucc 0) q476 q344)))
                                     have q1694 := Oom.FM.Forward.constImp (Oom.Miss false q1693) _ q1692
                                     have q1695 := Oom.fuse_pos _ _ _ _ _ _ q838 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q760
                                     have q1696 := Oom.fuse_pos _ _ _ _ _ _ q834 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1695 q766
                                     have q1697 := Oom.fuse_pos _ _ _ _ _ _ q843 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1696 q768
                                     have q1698 := Oom.fuse_pos _ _ _ _ _ _ q829 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1697 q804
                                     have q1699 := Oom.fuse_pos _ _ _ _ _ _ q847 rfl rfl rfl false _ q1698 q809
                                     have q1700 := Oom.fuse_right _ _ _ _ _ _ q1191 q498 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1701 := Oom.fuse_cancel _ _ _ _ _ _ q1700 q646 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1702 := Oom.fuse_both _ _ _ _ _ _ q1701 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1703 := Oom.fuse_pos _ _ _ _ _ _ q1702 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1699 q1684
                                     have q1704 := Oom.FM.Forward.constImp (Oom.Miss false q1693) _ q1703
                                     have q1705 := Oom.FM.Forward.lift3 _ _ _ _ q1474 q1686 q1694 q1704
                                     have q1706 := Oom.fuse_pos _ _ _ _ _ _ q1469 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1705)
                                     have q1707 := Oom.fuse_neg _ _ _ _ _ _ q1465 rfl rfl rfl false false q1706
                                     have q1708 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1460 q1707)
                                     have q1709 := Oom.fuse_pos _ _ _ _ _ _ q1438 rfl rfl rfl true _ q1457 q1708
                                     have q1710 := Oom.fuse_neg _ _ _ _ _ _ q1432 rfl rfl rfl false false q1709
                                     have q1711 := Oom.fuse_right _ _ _ _ _ _ q75 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1712 := Oom.fuse_cancel _ _ _ _ _ _ q1711 q425 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1713 := Oom.fuse_both _ _ _ _ _ _ q1712 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1714 := Oom.fuse_both _ _ _ _ _ _ q447 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q1715 := Oom.fuse_pos _ _ _ _ _ _ q1714 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q970
                                     have q1716 := Oom.fuse_pos _ _ _ _ _ _ q1713 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1715 q1454
                                     let q1717 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q935 q586)
                                     have q1718 := Oom.FM.Forward.constImp (Oom.Miss false q1717) _ q1716
                                     have q1719 := Oom.fuse_right _ _ _ _ _ _ q1191 q476 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1720 := Oom.fuse_right _ _ _ _ _ _ q1719 q498 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1721 := Oom.fuse_cancel _ _ _ _ _ _ q1720 q577 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1722 := Oom.fuse_both _ _ _ _ _ _ q1721 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1723 := Oom.fuse_pos _ _ _ _ _ _ q866 rfl rfl rfl false _ q1698 q864
                                     have q1724 := Oom.fuse_pos _ _ _ _ _ _ q863 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1723 q809
                                     have q1725 := Oom.fuse_pos _ _ _ _ _ _ q1722 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1724 q1708
                                     have q1726 := Oom.FM.Forward.constImp (Oom.Miss false q1717) _ q1725
                                     have q1727 := Oom.FM.Forward.lift3 _ _ _ _ q1426 q1710 q1718 q1726
                                     have q1728 := Oom.fuse_cancel _ _ _ _ _ _ q1409 q935 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1729 := Oom.fuse_both _ _ _ _ _ _ q1728 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1730 := Oom.fuse_pos _ _ _ _ _ _ q1729 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1727)
                                     have q1731 := Oom.fuse_neg _ _ _ _ _ _ q1421 rfl rfl rfl false false q1730
                                     have q1732 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1415 q1731)
                                     have q1733 := Oom.fuse_pos _ _ _ _ _ _ q1411 rfl rfl rfl true _ Oom.miss_zero q1732
                                     have q1734 := Oom.fuse_neg _ _ _ _ _ _ q1406 rfl rfl rfl false false q1733
                                     have q1735 := Oom.fuse_cancel _ _ _ _ _ _ q306 q295 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1736 := Oom.fuse_both _ _ _ _ _ _ q1735 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q1737 := Oom.fuse_cancel _ _ _ _ _ _ q75 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1738 := Oom.fuse_both _ _ _ _ _ _ q1737 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q1739 := Oom.fuse_pos _ _ _ _ _ _ q1738 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1002
                                     have q1740 := Oom.fuse_pos _ _ _ _ _ _ q1736 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1739 q1014
                                     let q1741 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q903 q501)
                                     have q1742 := Oom.FM.Forward.constImp (Oom.Miss false q1741) _ q1740
                                     have q1743 := Oom.fuse_cancel _ _ _ _ _ _ q1204 q916 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1744 := Oom.fuse_both _ _ _ _ _ _ q1743 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q1745 := Oom.fuse_pos _ _ _ _ _ _ q969 rfl rfl rfl false _ q1698 q970
                                     have q1746 := Oom.fuse_pos _ _ _ _ _ _ q967 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1745 q864
                                     have q1747 := Oom.fuse_pos _ _ _ _ _ _ q964 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1746 q809
                                     have q1748 := Oom.fuse_pos _ _ _ _ _ _ q1744 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1747 q1732
                                     have q1749 := Oom.FM.Forward.constImp (Oom.Miss false q1741) _ q1748
                                     have q1750 := Oom.FM.Forward.lift3 _ _ _ _ q1399 q1734 q1742 q1749
                                     have q1751 := Oom.fuse_cancel _ _ _ _ _ _ q1379 q903 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1752 := Oom.fuse_both _ _ _ _ _ _ q1751 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1753 := Oom.fuse_pos _ _ _ _ _ _ q1752 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1750)
                                     have q1754 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (512 * radixExtra))
                                     have q1755 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.L radixExtra) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1756 := Oom.fuse_left _ _ _ _ _ _ q1755 (Oom.L 512) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1757 := Oom.fuse_cancel _ _ _ _ _ _ q1756 (Oom.L (512 * radixExtra)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1758 := Oom.fuse_both _ _ _ _ _ _ q1757 Oom.dotU (Int.ofNat 0) (Int.negSucc 28) (Int.ofNat 29) (@Eq.refl ℤ (Int.ofNat 29))
                                     have q1759 := Oom.fuse_cancel _ _ _ _ _ _ q75 (Oom.L radixExtra) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1760 := Oom.fuse_both _ _ _ _ _ _ q1759 Oom.dotU (Int.ofNat 20) (Int.negSucc 19) (Int.ofNat 0) rfl
                                     have q1762 := Oom.eq_le _ radixExtra (@Eq.refl ℕ (2 ^ shield 20 :))
                                     have q1764 := fun (q1761 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L radixExtra) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 20)) Oom.dotZ))) :)) =>
                                       Oom.Laws.L_leRow _ _ q1762 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q1761)
                                     have q1765 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 20 :))
                                     have q1766 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 20)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 20)))
                                     have q1767 := Oom.fuse_cancel _ _ _ _ _ _ q75 (Oom.V (shield 20)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1768 := Oom.fuse_both _ _ _ _ _ _ q1767 Oom.dotU (Int.ofNat 20) (Int.negSucc 19) (Int.ofNat 0) rfl
                                     have q1769 := Oom.fuse_pos _ _ _ _ _ _ q1768 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1766
                                     have q1770 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.V (shield 20)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1771 := Oom.fuse_cancel _ _ _ _ _ _ q1770 (Oom.L (2 ^ shield 20) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1772 := Oom.fuse_both _ _ _ _ _ _ q1771 Oom.dotU (Int.ofNat 0) (Int.negSucc 19) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
                                     have q1773 := Oom.fuse_neg _ _ _ _ _ _ q1772 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1769
                                     have q1774 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 20)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 20)) Oom.dotZ))) :) _ q1765 q1773
                                     have q1775 := Oom.fuse_cancel _ _ _ _ _ _ q75 (Oom.L (2 ^ shield 20) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1776 := Oom.fuse_both _ _ _ _ _ _ q1775 Oom.dotU (Int.ofNat 20) (Int.negSucc 19) (Int.ofNat 0) rfl
                                     have q1777 := Oom.fuse_pos _ _ _ _ _ _ q1776 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1774)
                                     have q1778 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.L (2 ^ shield 20) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1779 := Oom.fuse_cancel _ _ _ _ _ _ q1778 (Oom.L radixExtra) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1780 := Oom.fuse_both _ _ _ _ _ _ q1779 Oom.dotU (Int.ofNat 0) (Int.negSucc 19) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
                                     have q1781 := Oom.fuse_neg _ _ _ _ _ _ q1780 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1777
                                     have q1782 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1764 q1781)
                                     have q1783 := Oom.fuse_pos _ _ _ _ _ _ q1760 rfl rfl rfl true _ Oom.miss_zero q1782
                                     have q1784 := Oom.fuse_left _ _ _ _ _ _ q75 (Oom.L radixExtra) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1785 := Oom.fuse_cancel _ _ _ _ _ _ q1784 (Oom.L 512) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1786 := Oom.fuse_both _ _ _ _ _ _ q1785 Oom.dotU (Int.ofNat 29) (Int.negSucc 8) (Int.ofNat 20) rfl
                                     have q1787 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 512) 9 (@Eq.refl Bool true)
                                     have q1788 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 8) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 512) Oom.dotZ)) q1787
                                     have q1789 := Oom.fuse_pos _ _ _ _ _ _ q1786 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1783 q1788
                                     have q1790 := Oom.fuse_neg _ _ _ _ _ _ q1758 rfl rfl rfl false false q1789
                                     have q1791 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 10)
                                     have q1792 := Oom.fuse_cancel _ _ _ _ _ _ q1791 (Oom.L 512) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1793 := Oom.fuse_both _ _ _ _ _ _ q1792 Oom.dotU (Int.negSucc 0) (Int.negSucc 8) (Int.negSucc 0) rfl
                                     have q1794 := Oom.fuse_pos _ _ _ _ _ _ q1793 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1788
                                     have q1795 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (512 * radixExtra)) Oom.dotZ))) _ q1794
                                     have q1796 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 21)
                                     have q1797 := Oom.fuse_cancel _ _ _ _ _ _ q1796 (Oom.L radixExtra) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1798 := Oom.fuse_both _ _ _ _ _ _ q1797 Oom.dotU (Int.negSucc 0) (Int.negSucc 19) (Int.negSucc 0) rfl
                                     have q1799 := Oom.fuse_pos _ _ _ _ _ _ q1798 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1782
                                     have q1800 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (512 * radixExtra)) Oom.dotZ))) _ q1799
                                     have q1801 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (512 * radixExtra)) (Oom.dot (Int.negSucc 0) (Oom.L 512) (Oom.dot (Int.negSucc 0)
                                       (Oom.L radixExtra) Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 512) Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 0) (Oom.L radixExtra) Oom.dotZ))) _ q1754 q1790 q1795 q1800
                                     have q1802 := Oom.fuse_pos _ _ _ _ _ _ q1394 rfl rfl rfl true _ q1753 (Oom.FM.Forward.toHolds _ _ q1801)
                                     have q1803 := Oom.fuse_neg _ _ _ _ _ _ q1385 rfl rfl rfl false false q1802
                                     have q1804 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 30)
                                     have q1805 := Oom.fuse_cancel _ _ _ _ _ _ q1804 (Oom.L (512 * radixExtra)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1806 := Oom.fuse_both _ _ _ _ _ _ q1805 Oom.dotU (Int.negSucc 0) (Int.negSucc 28) (Int.negSucc 0) rfl
                                     have q1807 := Oom.fuse_pos _ _ _ _ _ _ q1806 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1801)
                                     let q1808 := Oom.dot (Int.negSucc 28) Oom.dotU (Oom.dot (Int.ofNat 1) q1362 q501)
                                     have q1809 := Oom.FM.Forward.constImp (Oom.Miss false q1808) _ q1807
                                     have q1810 := Oom.fuse_pos _ _ _ _ _ _ q1005 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1002
                                     have q1811 := Oom.fuse_pos _ _ _ _ _ _ q1001 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1810 q760
                                     have q1812 := Oom.fuse_pos _ _ _ _ _ _ q997 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1811 q766
                                     have q1813 := Oom.fuse_pos _ _ _ _ _ _ q1011 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1812 q768
                                     have q1814 := Oom.fuse_pos _ _ _ _ _ _ q993 rfl rfl rfl false _ q1813 q804
                                     have q1815 := Oom.fuse_pos _ _ _ _ _ _ q989 rfl rfl rfl false _ q1814 q1014
                                     have q1816 := Oom.fuse_pos _ _ _ _ _ _ q1017 rfl rfl rfl false _ q1815 q970
                                     have q1817 := Oom.fuse_pos _ _ _ _ _ _ q1019 rfl rfl rfl false _ q1816 q864
                                     have q1818 := Oom.fuse_pos _ _ _ _ _ _ q1021 rfl rfl rfl false _ q1817 q809
                                     have q1819 := Oom.fuse_cancel _ _ _ _ _ _ q1279 q903 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1820 := Oom.fuse_both _ _ _ _ _ _ q1819 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q1821 := Oom.fuse_pos _ _ _ _ _ _ q1820 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1818 (Oom.FM.Forward.toHolds _ _ q1750)
                                     have q1822 := Oom.FM.Forward.constImp (Oom.Miss false q1808) _ q1821
                                     have q1823 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1362 (Oom.dot (Int.negSucc 0) (Oom.L (512 * radixExtra)) q918)))) (Oom.Miss false (Oom.dot
                                       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (512 * radixExtra)) Oom.dotZ))) (Oom.Miss false q919) _ (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q3)) q1803 q1809 q1822
                                     have q1824 := Oom.fuse_pos _ _ _ _ _ _ q1381 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1823)
                                     have q1825 := Oom.fuse_neg _ _ _ _ _ _ q1373 rfl rfl rfl true true q1824
                                     have q1826 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
                                     have q1828 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q8))
                                     have q1832 := fun (q1829 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1306 (Oom.dot (Int.ofNat 1) (Oom.L c.k) (Oom.dot (Int.ofNat 1) q1255 Oom.dotZ)))))
                                       (q1830 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1306 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ q6 rfl) (@Oom.Order.restore _ _ _ _
                                       (@Oom.Order.ins _ q1306 _ _ _ (@Oom.Order.step _ _ q1255 _ _ _ rfl) rfl) q1829) q1830
                                     have q1835 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q5 * s.cells))
                                     have q1839 := fun (q1836 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1234 (Oom.dot (Int.ofNat 1) (Oom.L (slack s)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))))
                                       (q1837 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1234 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q5)) (@Oom.Order.restore _ _ _ _
                                       (@Oom.Order.ins _ q1234 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1836) q1837
                                     have q1844 := Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (s.src.G / c.r))
                                     have q1846 := fun (q1842 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1177 (Oom.dot (Int.negSucc 0) q1132 (Oom.dot (Int.ofNat 1) q425 Oom.dotZ))))) (q1843 : Oom.Miss false
                                       (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1177 Oom.dotZ))) => And.left q1844 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1177 _ _ _
                                       (@Oom.Order.step _ _ q425 q1132 _ _ rfl) rfl) q1842) q1843
                                     have q1859 := fun (q1 : Nat.lt q3 q9) => have q1364 := (fun (q1361 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1343 (Oom.dot (Int.negSucc 0) q1362 Oom.dotZ)))) => And.left
                                       (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1362 q1343 _ _ rfl) q1361) :); have q1827 := (Oom.combine _ _ _ q1360 (Oom.FM.Forward.lift1 _ _ q1364 q1825) q1826 :);
                                       have q1833 := (Oom.combine _ _ _ q1324 (Oom.combine _ _ _ q1341 q1827 q1828) q1832 :); have q1834 := (Oom.combine _ _ _ q1304 (Oom.Laws.L_leRow _ _ (Scale.k_upper c)) q1833 :);
                                       have q1840 := (Oom.combine _ _ _ q1253 (Oom.combine _ _ _ q1286 q1834 (And.left q1835)) q1839 :); have q1841 := (Oom.combine _ _ _ q1231 (Oom.Laws.L_leRow _ _ q1232) q1840 :);
                                       have q1847 := (Oom.combine _ _ _ q1159 (Oom.FM.Forward.lift1 _ _ q1162 q1175) (Oom.combine _ _ _ q1212 q1841 q1846) :); have q1848 := (Oom.combine _ _ _ q897 q1093
                                       (Oom.combine _ _ _ q1129 q1130 q1847) :); have q1849 := (Oom.combine _ _ _ q563 q575 (Oom.combine _ _ _ q631 q875 q1848) :); have q1850 := (Oom.combine _ _ _ q519
                                       (Oom.FM.Forward.lift1 _ _ q522 q532) q1849 :); have q1851 := (Oom.combine _ _ _ q496 (Oom.Laws.V_floor s.src.tBits) q1850 :); have q1852 := (Oom.combine _ _ _ q382 q455
                                       (Oom.combine _ _ _ q474 q1851 q454) :); have q1853 := (Oom.combine _ _ _ q324 (Oom.FM.Forward.lift1 _ _ q328 q339) q1852 :); have q1854 := (Oom.combine _ _ _ q257
                                       (Oom.FM.Forward.lift1 _ _ q261 q293) q1853 :); have q1855 := (Oom.combine _ _ _ q223 (Oom.FM.Forward.lift1 _ _ q226 q236) q1854 :); have q1856 := (Oom.combine _ _ _ q118
                                       (Oom.FM.Forward.lift1 _ _ q122 q201) q1855 :); have q1857 := (Oom.combine _ _ _ q65 (Oom.FM.Forward.lift1 _ _ q68 q79) q1856 :); (Oom.combine _ _ _ q24 (Oom.Laws.V_floor s.cellsBits) q1857 :)
                                     exact Nat.le_of_not_gt q1859))
  refine le_trans (le_of_eq ?_) ((Nat.cast_le (α := ℝ)).mpr h)
  unfold cost net radius Stage.cellBase
  push_cast
  ring

variable (π : c.Partition) {r : Rep s.src} (e : Cell s r)

section
variable (cmd : s.Pos → Command s.src r.key) (z : c.Tick → c.Setting)

lemma link_price (l : Line s) :
    Paid ((s.farView π).prod (hidden s))
      (fun p => link π (gather cmd z p.1) p.2 l)
      (net s - tailFee l) := by
  have terminal (t : Tip c.k) : ((s.farView π).prod (hidden s)).Has (s.terminal t)
      (fun p => input π (gather cmd z p.1) l.1 t) :=
    fun _ _ rel => input_read π cmd z l.1 t rel.1
  have u := paidEq _ (center l.1) (v := fun p => (p.2 l).1) (terminal (friend l))
    (fun _ _ rel => (rel.2 l).1 rfl)
  have v := paidEq _ _ (v := fun p => (p.2 l).2 (Fin.last s.Q)) (terminal (other l))
    (fun _ _ rel => edge_read l _ rel.2)
  refine ((u.mul v).congr (fun p => ?_)).mono ?_
  · simp [link, apply_ite (fun d : SignType => (d : ℚ))]
  · rw [bits, ← add_mul]
    refine (mul_le_mul_of_nonneg_right (add_le_add (friend_bound l) (other_bound l))
      (Nat.cast_nonneg _)).trans ?_
    unfold net tailFee
    exact le_of_eq (by ring)

lemma price (d : s.Descriptor) :
    Paid (s.farView π) (fun x => coeff π e d (gather cmd z x))
      (s.gridBase + fee c s.dst.hop (aggregate d)) := by
  have hs : Paid ((s.farView π).prod (hidden s))
      (fun p => check π (gather cmd z p.1) p.2)
      (∑ l : Line s, (net s - tailFee l)) :=
    (Paid.prod (link_price π cmd z)).congr (fun p => (cast_sign_prod _ _).symm)
  have hc (a : s.Pos) : Paid ((s.farView π).prod (hidden s))
      (fun p => e.coeff (d a) (image π (gather cmd z p.1) p.2 a))
      (s.cellBase + fee c s.dst.hop (d a)) := by
    have h := (e.price (d a)).place (center a) 1 one_pos
    simp only [one_smul, one_mul] at h
    exact h.pull _ (cell_read π cmd z a)
  refine ((hide s).sum (hs.mul (Paid.prod hc))).mono ?_
  rw [sum_quote, Finset.sum_sub_distrib, add_right_comm, sub_add_cancel, ← add_assoc]
  exact add_le_add (net_sufficient s) le_rfl

end

/-- Grid substitution from cell substitution -/
def spliced : Spliced π s r where
  coeff := coeff π e
  contract := contract π e
  price d cmd z := price π e cmd z d
  bank := { α := Guess e }
  small := small e
  run := run π e
  gates := gates π e
  spec := spec π e
  visited := visited π e

end Splice
end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
