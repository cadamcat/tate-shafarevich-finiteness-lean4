-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Stage

/-! Extension chain. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit Classical

variable {c : Scale} {s t u : Stage c} {n l : ℕ}

namespace Draft

variable {v : Draft s t} {w : Draft t u}
  (hv : v.Sound 0 n (quality c n)) (hw : w.Sound n l (aim c))

/-- Compose protocols on consecutive slot ranges: both choices, both sets of jobs. -/
abbrev append (hv : v.Sound 0 n (quality c n)) (hw : w.Sound n l (aim c)) : Draft s u where
  Seed := v.Seed × w.Seed
  Secret := v.Secret × w.Secret
  Index := v.Index ⊕ w.Index
  tape := v.tape.join w.tape (by simpa using hv.before) hw.after
  need d := v.need d ∧ w.need d
  valid a b i j := v.valid a b i.1 j.1 ∧ w.valid (v.info a i.1) (v.hide b j.1) i.2 j.2
  info a i := w.info (v.info a i.1) i.2
  hide b j := w.hide (v.hide b j.1) j.2
  jobs a i := serialTest (v.jobs a i.1) (w.jobs (v.info a i.1) i.2)

lemma pay_next (a b x) (ok : s.ok a b) (i j) :
    Near (aim c) (v.pay a b x i j)
      (∑ k, ∑ r, (append hv hw).pay a b x (i, k) (j, r)) := by
  by_cases h : v.valid a b i j
  · simpa [pay, append, h] using hw.near (v.info a i) (v.hide b j) x (hv.ok _ _ _ _ ok h)
  simp [pay, h, Near.refl]

variable (np : 0 < n) (lp : 0 < l) (fits : n + l ≤ c.p)

include np lp fits

set_option maxHeartbeats 4000000 in
/-- Summing new error over old public and private choices has limited precision cost (log
counts fit). Combining with existing error costs one more bit. -/
lemma next_near (a b x) (ok : s.ok a b) :
    Near (quality c (n + l)) (s.value a b x)
      (∑ i, ∑ j, (append hv hw).pay a b x i j) := by
  change Near _ _ (∑ i : v.Seed × w.Seed, ∑ j : v.Secret × w.Secret,
    (append hv hw).pay a b x i j)
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := v.Secret)]
  refine (hv.near _ _ x ok).trans (n := quality c n) ?_ ?_
  · refine Near.sum (m := quality c n + Nat.clog 2 (Nat.card v.Seed)) (fun i => ?_) le_rfl
    rw [sum_comm]
    refine Near.sum (pay_next hv hw a b x ok i) ?_
    have ha : Nat.clog 2 (Nat.card v.Seed) ≤ c.E := by
      (set_option backward.isDefEq.respectTransparency false in
       let q3 := Oom.V c.S
       let q4 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q3 Oom.dotZ)
       have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 q3 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q10 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       have q11 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q10
       have q15 := fun (q2 : Oom.Miss false q4 → False) (q5 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3 Oom.dotZ)) → False) => have q13 := (fun (q7 : Oom.Holds false q4) =>
         have q12 := (Oom.fuse_pos _ _ _ _ _ _ q11 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7 :); (q5 q12 :) :);
         (Oom.pivot _ _ (fun (q6 : Oom.Miss false q4) => q2 q6) q13 :)
       let q17 := Oom.V (shield 1000000000000000000 * c.dS)
       have q19 := fun (q16 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3 (Oom.dot (Int.negSucc 0) q17 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q17 q3 _ _ rfl) q16)
       have q20 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
       have q21 := Oom.fuse_left _ _ _ _ _ _ q20 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q23 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q24 := Oom.fuse_both _ _ _ _ _ _ q22 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q23
       have q25 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
       let q26 := Oom.V c.dS
       have q27 := Oom.fuse_left _ _ _ _ _ _ q25 q26 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
       have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q23
       let q31 := Oom.V (shield 1000000000000000000 * c.R)
       have q33 := fun (q30 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q26 (Oom.dot (Int.negSucc 0) q31 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q31 q26 _ _ rfl) q30)
       let q35 := Oom.V (shield 1000000000000000000 * c.R0)
       have q37 := fun (q34 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q35 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q35 _ _ _ rfl) q34)
       have q38 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
       have q39 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
       let q42 := Oom.V (shield 1000000000000000000 * c.M)
       have q44 := fun (q41 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q42 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q42 _ _ _ rfl) q41)
       have q45 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
       have q49 := fun (q47 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q47)
       have q50 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
       have q51 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q50)
       have q52 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
       have q54 := Oom.fuse_pos _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q51
       have q55 := Oom.fuse_left _ _ _ _ _ _ q20 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
       have q58 := Oom.fuse_neg _ _ _ _ _ _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q54
       have q59 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q49 q58)
       have q60 := Oom.fuse_pos _ _ _ _ _ _ q46 rfl rfl rfl true _ Oom.miss_zero q59
       have q61 := Oom.fuse_left _ _ _ _ _ _ q25 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
       have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q42 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q63 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
       have q64 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q63
       have q65 := Oom.fuse_neg _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q60
       have q66 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q42 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (@shield_eq _)) q65
       have q67 := Oom.fuse_cancel _ _ _ _ _ _ q38 q42 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
       have q69 := Oom.fuse_pos _ _ _ _ _ _ q68 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q66)
       have q70 := Oom.fuse_left _ _ _ _ _ _ q20 q42 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q71 := Oom.fuse_cancel _ _ _ _ _ _ q70 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q63
       have q73 := Oom.fuse_neg _ _ _ _ _ _ q72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q69
       have q74 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q44 q73)
       have q75 := Oom.fuse_pos _ _ _ _ _ _ q40 rfl rfl rfl true _ Oom.miss_zero q74
       have q76 := Oom.fuse_left _ _ _ _ _ _ q25 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
       have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q35 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q78 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
       have q79 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q78
       have q80 := Oom.fuse_neg _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q75
       have q81 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q35 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (@shield_eq _)) q80
       have q82 := Oom.fuse_cancel _ _ _ _ _ _ q38 q35 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
       have q84 := Oom.fuse_pos _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q81)
       have q85 := Oom.fuse_left _ _ _ _ _ _ q20 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q78
       have q88 := Oom.fuse_neg _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q84
       have q89 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q37 q88)
       have q90 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
       have q92 := Oom.fuse_pos _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q89
       have q93 := Oom.fuse_left _ _ _ _ _ _ q25 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
       have q94 := Oom.fuse_cancel _ _ _ _ _ _ q93 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q95 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
       have q96 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q95
       have q97 := Oom.fuse_neg _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q92
       have q98 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q31 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (@shield_eq _)) q97
       have q99 := Oom.fuse_cancel _ _ _ _ _ _ q38 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 0) rfl
       have q101 := Oom.fuse_pos _ _ _ _ _ _ q100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q98)
       have q102 := Oom.fuse_left _ _ _ _ _ _ q20 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q95
       have q105 := Oom.fuse_neg _ _ _ _ _ _ q104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q101
       have q106 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q33 q105)
       have q107 := Oom.fuse_cancel _ _ _ _ _ _ q38 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 0) rfl
       have q109 := Oom.fuse_pos _ _ _ _ _ _ q108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q106
       have q110 := Oom.fuse_neg _ _ _ _ _ _ q29 rfl rfl rfl false false q109
       have q111 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot (Int.negSucc 999999999999999999) q26 Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (@shield_eq _)) q110
       have q112 := Oom.fuse_cancel _ _ _ _ _ _ q38 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q113 := Oom.fuse_both _ _ _ _ _ _ q112 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
         (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
       have q114 := Oom.fuse_pos _ _ _ _ _ _ q113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q111)
       have q115 := Oom.fuse_neg _ _ _ _ _ _ q24 rfl rfl rfl false false q114
       let q117 := Oom.V c.dp
       let q118 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q117 (Oom.dot (Int.negSucc 999999999999999999) q3 Oom.dotZ))
       have q123 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
       have q124 := Oom.fuse_right _ _ _ _ _ _ q123 q3 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
       have q125 := Oom.fuse_cancel _ _ _ _ _ _ q124 q117 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q126 := Oom.fuse_both _ _ _ _ _ _ q125 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q130 := fun (q116 : Oom.Miss false q118 → False) (q119 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q117 Oom.dotZ)) → False) (q120 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
         (Int.negSucc 0) q3 Oom.dotZ))) => have q128 := (fun (q122 : Oom.Holds false q118) => have q127 := (Oom.fuse_pos _ _ _ _ _ _ q126 rfl rfl rfl true _ q120 q122 :); (q119 q127 :) :);
         (Oom.pivot _ _ (fun (q121 : Oom.Miss false q118) => q116 q121) q128 :)
       let q132 := Oom.V (shield 1000000000000000000 * c.S)
       have q134 := fun (q131 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q117 (Oom.dot (Int.negSucc 0) q132 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q132 q117 _ _ rfl) q131)
       have q135 := Oom.fuse_right _ _ _ _ _ _ q20 q3 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
       have q136 := Oom.fuse_left _ _ _ _ _ _ q135 q132 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 q117 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q139 := Oom.fuse_cancel _ _ _ _ _ _ q38 q3 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
       have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 q132 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q142 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q132 (Oom.dot (Int.negSucc 999999999999999999) q3 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (shield_eq 1000000000000000000))
       have q143 := Oom.fuse_pos _ _ _ _ _ _ q141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q142
       have q144 := Oom.fuse_neg _ _ _ _ _ _ q138 rfl rfl rfl false false q143
       let q146 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L n) (Oom.dot (Int.negSucc 9999999998999999999) q117 Oom.dotZ))
       have q151 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 9999999998999999999)
       have q152 := Oom.fuse_both _ _ _ _ _ _ q151 q117 (Int.ofNat 1) (Int.negSucc 9999999998999999999) (Int.negSucc 0) rfl
       have q153 := Oom.fuse_cancel _ _ _ _ _ _ q152 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q158 := fun (q145 : Oom.Miss true q146 → False) (q147 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L n) (Oom.dot (Int.ofNat 1) q117 Oom.dotZ))) → False) (q148 : Oom.Miss true (Oom.dot
         (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q117 Oom.dotZ))) => have q156 := (fun (q150 : Oom.Holds true q146) => have q155 := (Oom.fuse_pos _ _ _ _ _ _ q154 rfl rfl rfl false _ q148 q150 :); (q147 q155 :) :);
         (Oom.pivot _ _ (fun (q149 : Oom.Miss true q146) => q145 q149) q156 :)
       let q160 := Oom.L (width v.Seed)
       let q161 := Oom.L c.h
       let q162 := Oom.V c.h
       let q163 := Oom.V c.dT
       let q164 := Oom.dot (Int.negSucc 0) q161 (Oom.dot (Int.negSucc 0) q162 (Oom.dot (Int.negSucc 0) q163 (Oom.dot (Int.ofNat 4) q3 Oom.dotZ)))
       let q165 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q160 q164)
       have q170 := Oom.fuse_cancel _ _ _ _ _ _ q38 q3 (Int.negSucc 3) (Int.ofNat 4) rfl
       have q171 := Oom.fuse_left _ _ _ _ _ _ q170 q117 (Int.negSucc 9999999998999999999) (Int.negSucc 9999999998999999999) rfl
       have q172 := Oom.fuse_cancel _ _ _ _ _ _ q171 q163 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q173 := Oom.fuse_cancel _ _ _ _ _ _ q172 q162 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q174 := Oom.fuse_left _ _ _ _ _ _ q173 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q175 := Oom.fuse_cancel _ _ _ _ _ _ q174 q161 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q176 := Oom.fuse_cancel _ _ _ _ _ _ q175 q160 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q181 := fun (q159 : Oom.Miss true q165 → False) (q166 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q160 (Oom.dot (Int.ofNat 1) q161 (Oom.dot (Int.ofNat 1) (Oom.L n) (Oom.dot (Int.ofNat 1) q162
         (Oom.dot (Int.ofNat 1) q163 (Oom.dot (Int.negSucc 9999999998999999999) q117 (Oom.dot (Int.negSucc 3) q3 Oom.dotZ)))))))) → False) (q167 : Oom.Miss true q146) => have q179 := (fun (q169 : Oom.Holds true q165) =>
         have q178 := (Oom.fuse_pos _ _ _ _ _ _ q177 rfl rfl rfl false _ q167 q169 :); (q166 q178 :) :); (Oom.pivot _ _ (fun (q168 : Oom.Miss true q165) => q159 q168) q179 :)
       let q183 := Oom.L (Nat.clog 2 (Nat.card v.Seed))
       let q184 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q183 (Oom.dot (Int.ofNat 1) q160 Oom.dotZ))
       have q189 := Oom.fuse_left _ _ _ _ _ _ q38 q3 (Int.ofNat 4) (Int.ofNat 4) rfl
       have q190 := Oom.fuse_left _ _ _ _ _ _ q189 q163 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q191 := Oom.fuse_left _ _ _ _ _ _ q190 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q192 := Oom.fuse_left _ _ _ _ _ _ q191 q161 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q193 := Oom.fuse_right _ _ _ _ _ _ q192 q160 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 q183 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q199 := fun (q182 : Oom.Miss false q184 → False) (q185 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q183 q164)) → False) (q186 : Oom.Miss true q165) => have q197 := (fun (q188 : Oom.Holds false q184) =>
         have q196 := (Oom.fuse_pos _ _ _ _ _ _ q195 rfl rfl rfl true _ q186 q188 :); (q185 q196 :) :); (Oom.pivot _ _ (fun (q187 : Oom.Miss false q184) => q182 q187) q197 :)
       have q200 := Oom.Push.cLog _ _ (@Bus.card _ _ (@pins c s t v))
       have q201 := Oom.fuse_right _ _ _ _ _ _ q20 q160 (Int.ofNat 1) (Int.negSucc 0) rfl
       let q202 := Oom.L (Nat.clog 2 (2 ^ width v.Seed))
       have q203 := Oom.fuse_left _ _ _ _ _ _ q201 q202 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q204 := Oom.fuse_cancel _ _ _ _ _ _ q203 q183 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q206 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q202 (Oom.dot (Int.ofNat 1) q160 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.C.two _)))
       have q207 := Oom.fuse_cancel _ _ _ _ _ _ q38 q160 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q208 := Oom.fuse_cancel _ _ _ _ _ _ q207 q202 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q209 := Oom.fuse_both _ _ _ _ _ _ q208 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q210 := Oom.fuse_pos _ _ _ _ _ _ q209 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q206
       have q211 := Oom.fuse_neg _ _ _ _ _ _ q205 rfl rfl rfl false false q210
       have q212 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q183 (Oom.dot (Int.ofNat 1) q202 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q200) q211
       let q214 := Oom.L c.E
       have q217 := Oom.fuse_right _ _ _ _ _ _ q20 q3 (Int.ofNat 4) (Int.negSucc 3) rfl
       have q218 := Oom.fuse_right _ _ _ _ _ _ q217 q163 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q219 := Oom.fuse_right _ _ _ _ _ _ q218 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q220 := Oom.fuse_right _ _ _ _ _ _ q219 q161 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q221 := Oom.fuse_left _ _ _ _ _ _ q220 q214 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q222 := Oom.fuse_cancel _ _ _ _ _ _ q221 q183 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q223 := Oom.fuse_both _ _ _ _ _ _ q222 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q224 := Oom.fuse_cancel _ _ _ _ _ _ q170 q163 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q225 := Oom.fuse_cancel _ _ _ _ _ _ q224 q162 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q226 := Oom.fuse_cancel _ _ _ _ _ _ q225 q161 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q227 := Oom.fuse_cancel _ _ _ _ _ _ q226 q214 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       let q230 := Oom.L (c.T * c.P)
       let q231 := Oom.dot (Int.negSucc 0) q230 Oom.dotZ
       have q233 := fun (q229 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q214 q231))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.E_eq c))) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q230 q214 _ q231 rfl) q229)
       let q235 := Oom.L c.P
       let q236 := Oom.L c.T
       have q240 := fun (q234 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q230 (Oom.dot (Int.negSucc 0) q235 (Oom.dot (Int.negSucc 0) q236 Oom.dotZ))))) (q237 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
         (Oom.dot (Int.negSucc 0) q236 Oom.dotZ))) (q238 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q235 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q230 _ _ _
         (@Oom.Order.step _ _ q236 q235 _ _ rfl) rfl) q234) q237 q238
       have q241 := Oom.fuse_left _ _ _ _ _ _ q218 q236 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q242 := Oom.fuse_right _ _ _ _ _ _ q241 q162 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q243 := Oom.fuse_right _ _ _ _ _ _ q242 q161 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q244 := Oom.fuse_left _ _ _ _ _ _ q243 q235 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 q230 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q247 := Oom.fuse_left _ _ _ _ _ _ q170 q163 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q248 := Oom.fuse_left _ _ _ _ _ _ q247 q236 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q249 := Oom.fuse_cancel _ _ _ _ _ _ q248 q162 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q250 := Oom.fuse_cancel _ _ _ _ _ _ q249 q161 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q251 := Oom.fuse_cancel _ _ _ _ _ _ q250 q235 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       let q254 := Oom.L (2 ^ c.dT)
       have q256 := fun (q253 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q236 (Oom.dot (Int.negSucc 0) q254 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.T_eq c)))
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q254 q236 _ _ rfl) q253)
       have q257 := Oom.fuse_right _ _ _ _ _ _ q20 q163 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q258 := Oom.fuse_left _ _ _ _ _ _ q257 q254 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q259 := Oom.fuse_cancel _ _ _ _ _ _ q258 q236 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q261 := Oom.fuse_cancel _ _ _ _ _ _ q38 q163 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q262 := Oom.fuse_cancel _ _ _ _ _ _ q261 q254 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q264 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q254 (Oom.dot (Int.negSucc 0) q163 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT)))
       have q265 := Oom.fuse_pos _ _ _ _ _ _ q263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q264
       have q266 := Oom.fuse_neg _ _ _ _ _ _ q260 rfl rfl rfl false false q265
       have q267 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q256 q266)
       have q268 := Oom.fuse_cancel _ _ _ _ _ _ q261 q236 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q269 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q270 := Oom.fuse_pos _ _ _ _ _ _ q269 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q267
       let q272 := 2 ^ c.h
       let q273 := q272 * c.h
       let q274 := Oom.L (q273 / c.s ^ 4)
       let q275 := Oom.dot (Int.negSucc 0) q274 Oom.dotZ
       have q277 := fun (q271 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q235 q275))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@Scale.P_eq c))) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q274 q235 _ q275 rfl) q271)
       have q278 := Oom.fuse_right _ _ _ _ _ _ q217 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q279 := Oom.fuse_right _ _ _ _ _ _ q278 q161 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q280 := Oom.fuse_left _ _ _ _ _ _ q279 q274 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q281 := Oom.fuse_cancel _ _ _ _ _ _ q280 q235 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q283 := Oom.fuse_cancel _ _ _ _ _ _ q170 q162 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q284 := Oom.fuse_cancel _ _ _ _ _ _ q283 q161 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q285 := Oom.fuse_cancel _ _ _ _ _ _ q284 q274 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q286 := Oom.fuse_both _ _ _ _ _ _ q285 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       let q288 := Oom.L (c.s ^ 4)
       let q289 := Oom.L q273
       let q290 := Oom.dot (Int.negSucc 0) q289 Oom.dotZ
       let q292 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q288 Oom.dotZ)
       have q293 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
       have q294 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q293)
       have q295 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q294)
       have q296 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q293)
       have q298 := fun (q287 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q274 (Oom.dot (Int.ofNat 1) q288 q290)))) (q291 : Oom.Miss false q292) => Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul
         (Binary.pow c.h q293) q295) (Binary.pow 4 q296) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q274 _ _ _ (@Oom.Order.step _ _ q289 q288 _ q290 rfl) rfl) q287) q291
       have q299 := Oom.fuse_left _ _ _ _ _ _ q279 q289 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q300 := Oom.fuse_left _ _ _ _ _ _ q299 q288 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q301 := Oom.fuse_cancel _ _ _ _ _ _ q300 q274 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q302 := Oom.fuse_both _ _ _ _ _ _ q301 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q303 := Oom.fuse_left _ _ _ _ _ _ q170 q162 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q304 := Oom.fuse_left _ _ _ _ _ _ q303 q161 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q305 := Oom.fuse_left _ _ _ _ _ _ q304 q289 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 q288 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q307 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q308 := Oom.fuse_cancel _ _ _ _ _ _ q38 q162 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q309 := Oom.fuse_cancel _ _ _ _ _ _ q308 q161 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q310 := Oom.fuse_cancel _ _ _ _ _ _ q309 q289 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q311 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       let q313 := Oom.L q272
       let q314 := Oom.dot (Int.negSucc 0) q313 Oom.dotZ
       have q318 := fun (q312 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q289 (Oom.dot (Int.negSucc 0) q161 q314)))) (q315 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q314)) (q316 : Oom.Miss false
         (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q161 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q289 _ _ _ (@Oom.Order.step _ _ q313 q161 _ q314 rfl) rfl) q312) q315 q316
       have q319 := Oom.fuse_right _ _ _ _ _ _ q20 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q320 := Oom.fuse_left _ _ _ _ _ _ q319 q313 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q321 := Oom.fuse_cancel _ _ _ _ _ _ q320 q161 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q322 := Oom.fuse_cancel _ _ _ _ _ _ q321 q289 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q323 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q324 := Oom.fuse_neg _ _ _ _ _ _ q323 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q308 q313 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
         (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powTwo_lo _ q272 rfl)))
       have q325 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
       have q326 := Oom.fuse_right _ _ _ _ _ _ q325 q117 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
       have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 q163 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q329 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
       have q330 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
       have q331 := Oom.fuse_right _ _ _ _ _ _ q329 q3 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q330
       have q332 := Oom.fuse_cancel _ _ _ _ _ _ q331 q117 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q333 := Oom.fuse_both _ _ _ _ _ _ q332 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q334 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q19 q115)
       have q335 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
         (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q336 := Oom.fuse_cancel _ _ _ _ _ _ q335 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q337 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q338 := Oom.fuse_both _ _ _ _ _ _ q336 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q337
       have q339 := Oom.fuse_pos _ _ _ _ _ _ q338 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q334
       have q340 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q134 q144)
       have q341 := Oom.fuse_pos _ _ _ _ _ _ q333 rfl rfl rfl false _ q339 q340
       let q343 := Oom.V (shield 1000000000000000000 * c.dJ)
       have q345 := fun (q342 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q163 (Oom.dot (Int.negSucc 0) q343 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q343 q163 _ _ rfl) q342)
       have q346 := Oom.fuse_right _ _ _ _ _ _ q20 q117 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
       have q347 := Oom.fuse_left _ _ _ _ _ _ q346 q343 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q348 := Oom.fuse_cancel _ _ _ _ _ _ q347 q163 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q349 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q350 := Oom.fuse_right _ _ _ _ _ _ q25 q117 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
       let q351 := Oom.V c.dJ
       have q352 := Oom.fuse_left _ _ _ _ _ _ q350 q351 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
       have q353 := Oom.fuse_cancel _ _ _ _ _ _ q352 q343 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       let q356 := Oom.V (shield 1000000000000000000 * c.dp)
       have q358 := fun (q355 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q351 (Oom.dot (Int.negSucc 0) q356 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q356 q351 _ _ rfl) q355)
       have q359 := Oom.fuse_right _ _ _ _ _ _ q20 q117 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
       have q360 := Oom.fuse_left _ _ _ _ _ _ q359 q356 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q361 := Oom.fuse_cancel _ _ _ _ _ _ q360 q351 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q362 := Oom.fuse_both _ _ _ _ _ _ q361 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q363 := Oom.fuse_cancel _ _ _ _ _ _ q38 q117 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
       have q364 := Oom.fuse_cancel _ _ _ _ _ _ q363 q356 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q365 := Oom.fuse_both _ _ _ _ _ _ q364 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q366 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q356 (Oom.dot (Int.negSucc 999999999999999999) q117 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (shield_eq 1000000000000000000))
       have q367 := Oom.fuse_pos _ _ _ _ _ _ q365 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q366
       have q368 := Oom.fuse_neg _ _ _ _ _ _ q362 rfl rfl rfl false false q367
       have q369 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q358 q368)
       have q370 := Oom.fuse_cancel _ _ _ _ _ _ q363 q351 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q371 := Oom.fuse_both _ _ _ _ _ _ q370 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q372 := Oom.fuse_pos _ _ _ _ _ _ q371 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q369
       have q373 := Oom.fuse_neg _ _ _ _ _ _ q354 rfl rfl rfl false false q372
       have q374 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q343 (Oom.dot (Int.negSucc 999999999999999999) q351 Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (shield_eq 1000000000000000000)) q373
       have q375 := Oom.fuse_cancel _ _ _ _ _ _ q38 q117 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
       have q376 := Oom.fuse_cancel _ _ _ _ _ _ q375 q343 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q377 := Oom.fuse_both _ _ _ _ _ _ q376 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q378 := Oom.fuse_pos _ _ _ _ _ _ q377 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q374)
       have q379 := Oom.fuse_neg _ _ _ _ _ _ q349 rfl rfl rfl false false q378
       have q380 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q345 q379)
       have q381 := Oom.fuse_pos _ _ _ _ _ _ q328 rfl rfl rfl false _ q341 q380
       let q383 := Oom.V (shield 1000000000000000000 * c.dT)
       have q385 := fun (q382 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q162 (Oom.dot (Int.negSucc 0) q383 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.h_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q383 q162 _ _ rfl) q382)
       have q386 := Oom.fuse_right _ _ _ _ _ _ q20 q163 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
       have q387 := Oom.fuse_left _ _ _ _ _ _ q386 q383 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q388 := Oom.fuse_cancel _ _ _ _ _ _ q387 q162 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q389 := Oom.fuse_both _ _ _ _ _ _ q388 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q390 := Oom.fuse_cancel _ _ _ _ _ _ q38 q163 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
       have q391 := Oom.fuse_cancel _ _ _ _ _ _ q390 q383 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q392 := Oom.fuse_both _ _ _ _ _ _ q391 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q393 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q383 (Oom.dot (Int.negSucc 999999999999999999) q163 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (shield_eq 1000000000000000000))
       have q394 := Oom.fuse_pos _ _ _ _ _ _ q392 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q393
       have q395 := Oom.fuse_neg _ _ _ _ _ _ q389 rfl rfl rfl false false q394
       have q396 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q385 q395)
       have q397 := Oom.fuse_right _ _ _ _ _ _ q38 q163 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
       have q398 := Oom.fuse_cancel _ _ _ _ _ _ q397 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q399 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q400 := Oom.fuse_pos _ _ _ _ _ _ q399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q381 q396
       have q401 := Oom.fuse_right _ _ _ _ _ _ q38 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q402 := Oom.fuse_cancel _ _ _ _ _ _ q401 q313 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q403 := Oom.fuse_both _ _ _ _ _ _ q402 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q404 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q313 (Oom.dot (Int.negSucc 0) q162 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q272))
       have q405 := Oom.fuse_pos _ _ _ _ _ _ q403 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q400 q404
       let q406 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q289 (Oom.dot (Int.negSucc 0) q161 (Oom.dot (Int.negSucc 0) q162 Oom.dotZ)))
       have q407 := Oom.FM.Forward.constImp (Oom.Miss false q406) _ q405
       let q409 := Oom.L (shield 1000000000000000000 * c.dT)
       have q411 := fun (q408 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q161 (Oom.dot (Int.negSucc 0) q409 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.h_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q409 q161 _ _ rfl) q408)
       let q413 := Oom.L c.dT
       have q417 := fun (q412 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q409 (Oom.dot (Int.negSucc 0) q413 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))))) (q414 : Oom.Miss false
         (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (q415 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q413 Oom.dotZ))) =>
         Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q409 _ _ _ (@Oom.Order.step _ _ _ q413 _ _ rfl) rfl) q412) q414 q415
       have q418 := Oom.fuse_left _ _ _ _ _ _ q20 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q419 := Oom.fuse_left _ _ _ _ _ _ q418 q413 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q420 := Oom.fuse_cancel _ _ _ _ _ _ q419 q409 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q421 := @Eq.refl ℤ (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000059)
       have q422 := Oom.fuse_both _ _ _ _ _ _ q420 Oom.dotU (Int.ofNat 0) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058)
         (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000059) q421
       let q424 := Oom.L (c.S ^ 4)
       have q426 := fun (q423 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q413 (Oom.dot (Int.negSucc 0) q424 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.dT_eq c)))
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q424 q413 _ _ rfl) q423)
       have q427 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.S ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
       have q428 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
       have q429 := Oom.fuse_left _ _ _ _ _ _ q428 (Oom.L c.S) (Int.negSucc 3) (Int.negSucc 0) rfl
       have q430 := Oom.fuse_cancel _ _ _ _ _ _ q429 q424 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q431 := Oom.fuse_both _ _ _ _ _ _ q430 Oom.dotU (Int.ofNat 0) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
       let q433 := Oom.L (2 ^ c.dS)
       have q435 := fun (q432 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.S) (Oom.dot (Int.negSucc 0) q433 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.S_eq c)))
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q433 _ _ _ rfl) q432)
       have q436 := Oom.fuse_left _ _ _ _ _ _ q20 q26 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q437 := Oom.fuse_cancel _ _ _ _ _ _ q436 q433 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q438 := Oom.fuse_both _ _ _ _ _ _ q437 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
       have q439 := Oom.fuse_neg _ _ _ _ _ _ q438 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q109
       have q440 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q433 (Oom.dot (Int.negSucc 0) q26 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dS))) q439
       have q441 := Oom.fuse_cancel _ _ _ _ _ _ q38 q433 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q442 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 0) rfl
       have q443 := Oom.fuse_pos _ _ _ _ _ _ q442 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q440)
       have q444 := Oom.fuse_left _ _ _ _ _ _ q20 q433 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q445 := Oom.fuse_cancel _ _ _ _ _ _ q444 (Oom.L c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q446 := Oom.fuse_both _ _ _ _ _ _ q445 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q95
       have q447 := Oom.fuse_neg _ _ _ _ _ _ q446 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q443
       have q448 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q435 q447)
       have q449 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q450 := Oom.fuse_both _ _ _ _ _ _ q449 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 0) rfl
       have q451 := Oom.fuse_pos _ _ _ _ _ _ q450 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q448
       have q452 := Oom.fuse_neg _ _ _ _ _ _ q431 rfl rfl rfl false false q451
       have q453 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q424 (Oom.dot (Int.negSucc 3) (Oom.L c.S) Oom.dotZ)))) _ q427 q452
       have q454 := Oom.fuse_cancel _ _ _ _ _ _ q38 q424 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q455 := Oom.fuse_both _ _ _ _ _ _ q454 Oom.dotU (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 0) rfl
       have q456 := Oom.fuse_pos _ _ _ _ _ _ q455 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q453)
       have q457 := Oom.fuse_left _ _ _ _ _ _ q20 q424 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q458 := Oom.fuse_cancel _ _ _ _ _ _ q457 q413 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q459 := @Eq.refl ℤ (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000)
       have q460 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.ofNat 0) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000) q459
       have q461 := Oom.fuse_neg _ _ _ _ _ _ q460 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q456
       have q462 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q426 q461)
       have q463 := Oom.fuse_left _ _ _ _ _ _ q38 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q464 := Oom.fuse_cancel _ _ _ _ _ _ q463 q413 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q465 := Oom.fuse_both _ _ _ _ _ _ q464 Oom.dotU (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000059) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
       have q466 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q467 := Oom.fuse_both _ _ _ _ _ _ q466 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
       have q468 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
       have q469 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q468
       have q470 := Oom.fuse_pos _ _ _ _ _ _ q467 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q469
       have q471 := Oom.fuse_pos _ _ _ _ _ _ q465 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q470 q462
       have q472 := Oom.fuse_neg _ _ _ _ _ _ q422 rfl rfl rfl false false q471
       have q473 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
       have q474 := Oom.fuse_cancel _ _ _ _ _ _ q473 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q475 := Oom.fuse_both _ _ _ _ _ _ q474 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
       have q476 := Oom.fuse_pos _ _ _ _ _ _ q475 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q469
       let q477 := Oom.dot (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058) Oom.dotU (Oom.dot (Int.ofNat 1) q409 Oom.dotZ)
       have q478 := Oom.FM.Forward.constImp (Oom.Miss false q477) _ q476
       have q479 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000001)
       have q480 := Oom.fuse_cancel _ _ _ _ _ _ q479 q413 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q481 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000)
       have q482 := Oom.fuse_both _ _ _ _ _ _ q480 Oom.dotU (Int.negSucc 0) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q481
       have q483 := Oom.fuse_pos _ _ _ _ _ _ q482 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q462
       have q484 := Oom.FM.Forward.constImp (Oom.Miss false q477) _ q483
       have q485 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q417 q472 q478 q484)
       have q486 := Oom.fuse_cancel _ _ _ _ _ _ q38 q409 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q487 := Oom.fuse_both _ _ _ _ _ _ q486 Oom.dotU (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000059) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058)
         (Int.ofNat 0) rfl
       have q488 := Oom.fuse_pos _ _ _ _ _ _ q487 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q485
       have q489 := Oom.fuse_left _ _ _ _ _ _ q20 q409 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q490 := Oom.fuse_cancel _ _ _ _ _ _ q489 q161 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q491 := Oom.fuse_both _ _ _ _ _ _ q490 Oom.dotU (Int.ofNat 0) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058)
         (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000059) q421
       have q492 := Oom.fuse_neg _ _ _ _ _ _ q491 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q488
       have q493 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q411 q492)
       have q494 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000060)
       have q495 := Oom.fuse_cancel _ _ _ _ _ _ q494 q161 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q496 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059)
       have q497 := Oom.fuse_both _ _ _ _ _ _ q495 Oom.dotU (Int.negSucc 0) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058) (Int.negSucc 0) q496
       have q498 := Oom.fuse_pos _ _ _ _ _ _ q497 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q493
       have q499 := Oom.FM.Forward.constImp (Oom.Miss false q406) _ q498
       have q500 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q318 q324 q407 q499)
       have q501 := Oom.fuse_pos _ _ _ _ _ _ q311 rfl rfl rfl true _ Oom.miss_zero q500
       have q502 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
       have q503 := Oom.fuse_right _ _ _ _ _ _ q428 q3 (Int.ofNat 4) (Int.negSucc 0) rfl
       let q504 := Oom.L c.s
       have q505 := Oom.fuse_left _ _ _ _ _ _ q503 q504 (Int.ofNat 4) (Int.ofNat 1) rfl
       have q506 := Oom.fuse_cancel _ _ _ _ _ _ q505 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q507 := Oom.fuse_both _ _ _ _ _ _ q506 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q508 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
       have q509 := Oom.fuse_right _ _ _ _ _ _ q20 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
       let q510 := Oom.L (2 ^ c.S)
       have q511 := Oom.fuse_left _ _ _ _ _ _ q509 q510 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q512 := Oom.fuse_cancel _ _ _ _ _ _ q511 q504 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q513 := Oom.fuse_both _ _ _ _ _ _ q512 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q514 := Oom.fuse_cancel _ _ _ _ _ _ q38 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q515 := Oom.fuse_cancel _ _ _ _ _ _ q514 q510 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q516 := Oom.fuse_both _ _ _ _ _ _ q515 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q517 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q510 (Oom.dot (Int.ofNat 1) q3 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S)))
       have q518 := Oom.fuse_pos _ _ _ _ _ _ q516 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q517
       have q519 := Oom.fuse_neg _ _ _ _ _ _ q513 rfl rfl rfl false false q518
       have q520 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q504 (Oom.dot (Int.ofNat 1) q510 Oom.dotZ)))) _ q508 q519
       have q521 := Oom.fuse_cancel _ _ _ _ _ _ q514 q504 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q522 := Oom.fuse_both _ _ _ _ _ _ q521 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q523 := Oom.fuse_pos _ _ _ _ _ _ q522 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q520)
       have q524 := Oom.fuse_neg _ _ _ _ _ _ q507 rfl rfl rfl false false q523
       have q525 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q526 := Oom.fuse_cancel _ _ _ _ _ _ q525 q3 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q527 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q528 := Oom.fuse_both _ _ _ _ _ _ q526 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q527
       have q529 := Oom.fuse_pos _ _ _ _ _ _ q528 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q334
       have q530 := Oom.fuse_cancel _ _ _ _ _ _ q217 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q531 := Oom.fuse_both _ _ _ _ _ _ q530 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q532 := Oom.fuse_neg _ _ _ _ _ _ q531 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q529
       have q533 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q288 (Oom.dot (Int.ofNat 4) q504 Oom.dotZ)))) (Oom.Miss false q292) _ q502 q524 q532
       have q534 := Oom.fuse_pos _ _ _ _ _ _ q307 rfl rfl rfl true _ q501 (Oom.FM.Forward.toHolds _ _ q533)
       have q535 := Oom.fuse_neg _ _ _ _ _ _ q302 rfl rfl rfl false false q534
       have q536 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
       have q537 := Oom.fuse_right _ _ _ _ _ _ q428 q3 (Int.negSucc 3) (Int.ofNat 1) rfl
       have q538 := Oom.fuse_left _ _ _ _ _ _ q537 q504 (Int.negSucc 3) (Int.negSucc 0) rfl
       have q539 := Oom.fuse_cancel _ _ _ _ _ _ q538 q288 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q540 := Oom.fuse_both _ _ _ _ _ _ q539 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q543 := fun (q541 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q504 (Oom.dot (Int.negSucc 0) q510 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c)))
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q510 q504 _ _ rfl) q541)
       have q544 := Oom.fuse_right _ _ _ _ _ _ q20 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q545 := Oom.fuse_left _ _ _ _ _ _ q544 q510 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q546 := Oom.fuse_cancel _ _ _ _ _ _ q545 q504 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q547 := Oom.fuse_both _ _ _ _ _ _ q546 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q548 := Oom.fuse_cancel _ _ _ _ _ _ q38 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q549 := Oom.fuse_cancel _ _ _ _ _ _ q548 q510 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q550 := Oom.fuse_both _ _ _ _ _ _ q549 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q551 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q510 (Oom.dot (Int.negSucc 0) q3 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S)))
       have q552 := Oom.fuse_pos _ _ _ _ _ _ q550 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q551
       have q553 := Oom.fuse_neg _ _ _ _ _ _ q547 rfl rfl rfl false false q552
       have q554 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q543 q553)
       have q555 := Oom.fuse_cancel _ _ _ _ _ _ q548 q504 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q556 := Oom.fuse_both _ _ _ _ _ _ q555 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q557 := Oom.fuse_pos _ _ _ _ _ _ q556 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q554
       have q558 := Oom.fuse_neg _ _ _ _ _ _ q540 rfl rfl rfl false false q557
       have q559 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q288 (Oom.dot (Int.negSucc 3) q504 Oom.dotZ)))) _ q536 q558
       have q560 := Oom.fuse_right _ _ _ _ _ _ q38 q3 (Int.negSucc 3) (Int.negSucc 3) rfl
       have q561 := Oom.fuse_cancel _ _ _ _ _ _ q560 q288 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q562 := Oom.fuse_both _ _ _ _ _ _ q561 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q563 := Oom.fuse_pos _ _ _ _ _ _ q528 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q334
       have q564 := Oom.fuse_pos _ _ _ _ _ _ q562 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q563 (Oom.FM.Forward.toHolds _ _ q559)
       have q565 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q274 (Oom.dot (Int.negSucc 0) q161 (Oom.dot (Int.negSucc 0) q162 (Oom.dot (Int.ofNat 4) q3 Oom.dotZ)))))) _ q564
       have q566 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q298 q535 q565)
       have q567 := Oom.fuse_pos _ _ _ _ _ _ q286 rfl rfl rfl true _ Oom.miss_zero q566
       have q568 := Oom.fuse_neg _ _ _ _ _ _ q282 rfl rfl rfl false false q567
       have q569 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q277 q568)
       have q570 := Oom.fuse_pos _ _ _ _ _ _ q252 rfl rfl rfl true _ q270 q569
       have q571 := Oom.fuse_neg _ _ _ _ _ _ q246 rfl rfl rfl false false q570
       have q572 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
       have q573 := Oom.fuse_right _ _ _ _ _ _ q572 q3 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
       have q574 := Oom.fuse_cancel _ _ _ _ _ _ q573 q117 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q575 := Oom.fuse_both _ _ _ _ _ _ q574 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q576 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
         (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q577 := Oom.fuse_cancel _ _ _ _ _ _ q576 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q578 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q579 := Oom.fuse_both _ _ _ _ _ _ q577 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q578
       have q580 := Oom.fuse_pos _ _ _ _ _ _ q579 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q334
       have q581 := Oom.fuse_pos _ _ _ _ _ _ q575 rfl rfl rfl false _ q580 q340
       have q582 := Oom.fuse_right _ _ _ _ _ _ q38 q117 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
       have q583 := Oom.fuse_cancel _ _ _ _ _ _ q582 q163 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q584 := Oom.fuse_both _ _ _ _ _ _ q583 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q585 := Oom.fuse_pos _ _ _ _ _ _ q584 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q581 q380
       have q586 := Oom.fuse_right _ _ _ _ _ _ q38 q163 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q587 := Oom.fuse_cancel _ _ _ _ _ _ q586 q236 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q588 := Oom.fuse_both _ _ _ _ _ _ q587 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q589 := Oom.fuse_pos _ _ _ _ _ _ q588 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q585 q267
       let q590 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q230 q164)
       have q591 := Oom.FM.Forward.constImp (Oom.Miss false q590) _ q589
       have q592 := Oom.fuse_right _ _ _ _ _ _ q38 q3 (Int.ofNat 4) (Int.ofNat 4) rfl
       have q593 := Oom.fuse_right _ _ _ _ _ _ q592 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q594 := Oom.fuse_right _ _ _ _ _ _ q593 q161 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q595 := Oom.fuse_cancel _ _ _ _ _ _ q594 q235 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q596 := Oom.fuse_both _ _ _ _ _ _ q595 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q597 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
       have q598 := Oom.fuse_left _ _ _ _ _ _ q597 q3 (Int.ofNat 4) (Int.ofNat 1) rfl
       have q599 := Oom.fuse_right _ _ _ _ _ _ q598 q163 (Int.negSucc 999999999999999999) (Int.negSucc 249999999999999999) rfl
       have q600 := Oom.fuse_cancel _ _ _ _ _ _ q599 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q601 := Oom.fuse_both _ _ _ _ _ _ q600 Oom.dotU (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059) (Int.ofNat 0)
         (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000014) rfl
       have q602 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000) (Int.ofNat 1)
       have q603 := Oom.fuse_left _ _ _ _ _ _ q602 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q604 := Oom.fuse_right _ _ _ _ _ _ q603 q117 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 249999999999999999999999999999999999999999999999999999) rfl
       have q605 := Oom.fuse_cancel _ _ _ _ _ _ q604 q163 (Int.negSucc 249999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q606 := Oom.fuse_both _ _ _ _ _ _ q605 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000014) (Int.ofNat 0)
         (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000014) rfl
       have q607 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
       have q608 := @Eq.refl ℤ (Int.negSucc 249999999999999999999999999999999999999999999999999999999999999999999998)
       have q609 := Oom.fuse_both _ _ _ _ _ _ q607 q3 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 249999999999999999999999999999999999999999999999999999999999999999999998) q608
       have q610 := Oom.fuse_cancel _ _ _ _ _ _ q609 q117 (Int.negSucc 249999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q611 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000014)
       have q612 := Oom.fuse_both _ _ _ _ _ _ q610 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000014) (Int.ofNat 0)
         (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000014) q611
       have q613 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 249999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 249999999999999999999999999999999999999999999999999999999999999999999999000000000000000001000000000000000000000000000000000000000000000000000000000000000000000015)
       have q614 := Oom.fuse_cancel _ _ _ _ _ _ q613 q3 (Int.negSucc 249999999999999999999999999999999999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q615 := @Eq.refl ℤ (Int.negSucc 249999999999999999999999999999999999999999999999999999999999999999999999000000000000000001000000000000000000000000000000000000000000000000000000000000000000000014)
       have q616 := Oom.fuse_both _ _ _ _ _ _ q614 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000014)
         (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q615
       have q617 := Oom.fuse_pos _ _ _ _ _ _ q616 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q334
       have q618 := Oom.fuse_pos _ _ _ _ _ _ q612 rfl rfl rfl false _ q617 q340
       have q619 := Oom.fuse_pos _ _ _ _ _ _ q606 rfl rfl rfl false _ q618 q380
       have q620 := Oom.fuse_pos _ _ _ _ _ _ q601 rfl rfl rfl false _ q619 q396
       have q621 := Oom.fuse_left _ _ _ _ _ _ q189 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q622 := Oom.fuse_cancel _ _ _ _ _ _ q621 q161 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q623 := Oom.fuse_both _ _ _ _ _ _ q622 Oom.dotU (Int.negSucc 0) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058)
         (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059) q496
       have q624 := Oom.fuse_pos _ _ _ _ _ _ q623 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q620 q493
       have q625 := Oom.fuse_pos _ _ _ _ _ _ q596 rfl rfl rfl false _ q624 q569
       have q626 := Oom.FM.Forward.constImp (Oom.Miss false q590) _ q625
       have q627 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q240 q571 q591 q626)
       have q628 := Oom.fuse_cancel _ _ _ _ _ _ q226 q230 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q629 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q630 := Oom.fuse_pos _ _ _ _ _ _ q629 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q627
       have q631 := Oom.fuse_left _ _ _ _ _ _ q220 q230 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q632 := Oom.fuse_cancel _ _ _ _ _ _ q631 q214 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q633 := Oom.fuse_both _ _ _ _ _ _ q632 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q634 := Oom.fuse_neg _ _ _ _ _ _ q633 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q630
       have q635 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q233 q634)
       have q636 := Oom.fuse_pos _ _ _ _ _ _ q228 rfl rfl rfl true _ Oom.miss_zero q635
       have q637 := Oom.fuse_neg _ _ _ _ _ _ q223 rfl rfl rfl true true q636
       have q639 := Oom.fuse_right _ _ _ _ _ _ q20 q3 (Int.negSucc 3) (Int.ofNat 4) rfl
       have q640 := Oom.fuse_right _ _ _ _ _ _ q639 q117 (Int.negSucc 9999999998999999999) (Int.ofNat 9999999999000000000) rfl
       have q641 := Oom.fuse_right _ _ _ _ _ _ q640 q163 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q642 := Oom.fuse_right _ _ _ _ _ _ q641 q162 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q643 := Oom.fuse_right _ _ _ _ _ _ q642 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q644 := Oom.fuse_right _ _ _ _ _ _ q643 q161 (Int.ofNat 1) (Int.negSucc 0) rfl
       let q645 := Oom.L (n * charge c)
       have q646 := Oom.fuse_left _ _ _ _ _ _ q644 q645 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q647 := Oom.fuse_cancel _ _ _ _ _ _ q646 q160 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q648 := Oom.fuse_both _ _ _ _ _ _ q647 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q649 := Oom.fuse_cancel _ _ _ _ _ _ q38 q3 (Int.ofNat 4) (Int.negSucc 3) rfl
       have q650 := Oom.fuse_cancel _ _ _ _ _ _ q649 q117 (Int.ofNat 9999999999000000000) (Int.negSucc 9999999998999999999) rfl
       have q651 := Oom.fuse_cancel _ _ _ _ _ _ q650 q163 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q652 := Oom.fuse_cancel _ _ _ _ _ _ q651 q162 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q653 := Oom.fuse_cancel _ _ _ _ _ _ q652 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q654 := Oom.fuse_cancel _ _ _ _ _ _ q653 q161 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q655 := Oom.fuse_cancel _ _ _ _ _ _ q654 q645 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q656 := Oom.fuse_both _ _ _ _ _ _ q655 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       let q658 := Oom.L (charge c)
       have q660 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (n * charge c))
       have q662 := fun (q657 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q645 (Oom.dot (Int.ofNat 1) q658 (Oom.dot (Int.ofNat 1) (Oom.L n) Oom.dotZ))))) (q659 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
         (Oom.dot (Int.negSucc 0) q645 Oom.dotZ))) => And.left q660 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q645 _ _ _ (@Oom.Order.step _ _ _ q658 _ _ rfl) rfl) q657) q659
       have q663 := Oom.fuse_cancel _ _ _ _ _ _ q642 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q664 := Oom.fuse_right _ _ _ _ _ _ q663 q161 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q665 := Oom.fuse_left _ _ _ _ _ _ q664 q658 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q666 := Oom.fuse_cancel _ _ _ _ _ _ q665 q645 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q667 := Oom.fuse_both _ _ _ _ _ _ q666 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q668 := Oom.eq_le (charge c) _ (@Eq.refl ℕ (toll c (shield 1000000000)))
       have q669 := Oom.fuse_right _ _ _ _ _ _ q642 q161 (Int.ofNat 1) (Int.negSucc 0) rfl
       let q670 := Oom.L (toll c (shield 1000000000))
       have q671 := Oom.fuse_left _ _ _ _ _ _ q669 q670 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q672 := Oom.fuse_cancel _ _ _ _ _ _ q671 q658 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q673 := Oom.fuse_both _ _ _ _ _ _ q672 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       let q675 := shield 1000000000 * c.dp
       let q676 := 2 ^ q675
       let q677 := Oom.L (c.E / c.H * q676)
       let q678 := Oom.L q676
       let q679 := Oom.L (c.E / c.H)
       have q682 := fun (q674 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q677 (Oom.dot (Int.ofNat 1) q678 (Oom.dot (Int.ofNat 1) q679 Oom.dotZ))))) (q680 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
         (Oom.dot (Int.negSucc 0) q677 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q676 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q677 _ _ _ (@Oom.Order.step _ _ q679 q678 _ _ rfl) rfl) q674) q680
       have q683 := Oom.fuse_left _ _ _ _ _ _ q669 q679 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q684 := Oom.fuse_left _ _ _ _ _ _ q683 q678 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q685 := Oom.fuse_cancel _ _ _ _ _ _ q684 q677 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q686 := Oom.fuse_both _ _ _ _ _ _ q685 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q687 := Oom.fuse_both _ _ _ _ _ _ q189 q117 (Int.ofNat 9999999999000000000) (Int.ofNat 1000000000) (Int.ofNat 10000000000000000000) rfl
       have q688 := Oom.fuse_left _ _ _ _ _ _ q687 q163 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q689 := Oom.fuse_left _ _ _ _ _ _ q688 q162 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q690 := Oom.fuse_left _ _ _ _ _ _ q689 q161 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q691 := Oom.fuse_left _ _ _ _ _ _ q690 q679 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q692 := Oom.fuse_cancel _ _ _ _ _ _ q691 q678 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q693 := Oom.fuse_both _ _ _ _ _ _ q692 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q694 := Oom.fuse_cancel _ _ _ _ _ _ q649 q117 (Int.ofNat 10000000000000000000) (Int.negSucc 9999999999999999999) rfl
       have q695 := Oom.fuse_cancel _ _ _ _ _ _ q694 q163 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q696 := Oom.fuse_cancel _ _ _ _ _ _ q695 q162 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q697 := Oom.fuse_cancel _ _ _ _ _ _ q696 q161 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q698 := Oom.fuse_cancel _ _ _ _ _ _ q697 q679 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q699 := Oom.fuse_both _ _ _ _ _ _ q698 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q703 := fun (q700 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q679 (Oom.dot (Int.negSucc 0) (Oom.L c.H) (Oom.dot (Int.ofNat 1) q214 Oom.dotZ))))) (q701 : Oom.Miss false (Oom.dot
         (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q679 Oom.dotZ))) => And.left (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.E / c.H))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q679 _ _ _
         (@Oom.Order.step _ _ q214 _ _ _ rfl) rfl) q700) q701
       have q704 := Oom.fuse_right _ _ _ _ _ _ q639 q117 (Int.negSucc 9999999999999999999) (Int.ofNat 10000000000000000000) rfl
       have q705 := Oom.fuse_right _ _ _ _ _ _ q704 q163 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q706 := Oom.fuse_right _ _ _ _ _ _ q705 q162 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q707 := Oom.fuse_right _ _ _ _ _ _ q706 q161 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q708 := Oom.fuse_left _ _ _ _ _ _ q707 q214 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q709 := Oom.fuse_left _ _ _ _ _ _ q708 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q710 := Oom.fuse_cancel _ _ _ _ _ _ q709 q679 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q711 := Oom.fuse_both _ _ _ _ _ _ q710 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q712 := Oom.fuse_cancel _ _ _ _ _ _ q189 q117 (Int.ofNat 10000000000000000000) (Int.negSucc 9999999999999999999) rfl
       have q713 := Oom.fuse_left _ _ _ _ _ _ q712 q163 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q714 := Oom.fuse_left _ _ _ _ _ _ q713 q162 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q715 := Oom.fuse_left _ _ _ _ _ _ q714 q161 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q716 := Oom.fuse_left _ _ _ _ _ _ q715 q214 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q717 := Oom.fuse_cancel _ _ _ _ _ _ q716 (Oom.L c.H) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q718 := Oom.fuse_both _ _ _ _ _ _ q717 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q719 := Oom.fuse_cancel _ _ _ _ _ _ q649 q163 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q720 := Oom.fuse_cancel _ _ _ _ _ _ q719 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q721 := Oom.fuse_cancel _ _ _ _ _ _ q720 q161 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q722 := Oom.fuse_cancel _ _ _ _ _ _ q721 q214 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q723 := Oom.fuse_both _ _ _ _ _ _ q722 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q724 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.E_eq c))
       have q725 := Oom.fuse_right _ _ _ _ _ _ q639 q163 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q726 := Oom.fuse_right _ _ _ _ _ _ q725 q162 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q727 := Oom.fuse_right _ _ _ _ _ _ q726 q161 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q728 := Oom.fuse_left _ _ _ _ _ _ q727 q230 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q729 := Oom.fuse_cancel _ _ _ _ _ _ q728 q214 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q730 := Oom.fuse_both _ _ _ _ _ _ q729 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q733 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.T * c.P))
       have q735 := fun (q731 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q230 (Oom.dot (Int.ofNat 1) q235 (Oom.dot (Int.ofNat 1) q236 Oom.dotZ))))) (q732 : Oom.Miss false (Oom.dot
         (Int.negSucc 0) Oom.dotU q231)) => And.left q733 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q230 _ _ _ (@Oom.Order.step _ _ q236 q235 _ _ rfl) rfl) q731) q732
       have q736 := Oom.fuse_left _ _ _ _ _ _ q725 q236 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q737 := Oom.fuse_right _ _ _ _ _ _ q736 q162 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q738 := Oom.fuse_right _ _ _ _ _ _ q737 q161 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q739 := Oom.fuse_left _ _ _ _ _ _ q738 q235 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q740 := Oom.fuse_cancel _ _ _ _ _ _ q739 q230 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q741 := Oom.fuse_both _ _ _ _ _ _ q740 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q742 := Oom.fuse_left _ _ _ _ _ _ q649 q163 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q743 := Oom.fuse_left _ _ _ _ _ _ q742 q236 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q744 := Oom.fuse_cancel _ _ _ _ _ _ q743 q162 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q745 := Oom.fuse_cancel _ _ _ _ _ _ q744 q161 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q746 := Oom.fuse_cancel _ _ _ _ _ _ q745 q235 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q747 := Oom.fuse_both _ _ _ _ _ _ q746 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q748 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
       have q749 := Oom.fuse_right _ _ _ _ _ _ q20 q163 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q750 := Oom.fuse_left _ _ _ _ _ _ q749 q254 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q751 := Oom.fuse_cancel _ _ _ _ _ _ q750 q236 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q752 := Oom.fuse_both _ _ _ _ _ _ q751 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q753 := Oom.fuse_cancel _ _ _ _ _ _ q38 q163 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q754 := Oom.fuse_cancel _ _ _ _ _ _ q753 q254 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q755 := Oom.fuse_both _ _ _ _ _ _ q754 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q756 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q254 (Oom.dot (Int.ofNat 1) q163 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dT)))
       have q757 := Oom.fuse_pos _ _ _ _ _ _ q755 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q756
       have q758 := Oom.fuse_neg _ _ _ _ _ _ q752 rfl rfl rfl false false q757
       have q759 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q236 (Oom.dot (Int.ofNat 1) q254 Oom.dotZ)))) _ q748 q758
       have q760 := Oom.fuse_cancel _ _ _ _ _ _ q753 q236 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q761 := Oom.fuse_both _ _ _ _ _ _ q760 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q762 := Oom.fuse_pos _ _ _ _ _ _ q761 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q759)
       have q763 := Oom.fuse_right _ _ _ _ _ _ q639 q162 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q764 := Oom.fuse_right _ _ _ _ _ _ q763 q161 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q765 := Oom.fuse_left _ _ _ _ _ _ q764 q274 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q766 := Oom.fuse_cancel _ _ _ _ _ _ q765 q235 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q767 := Oom.fuse_both _ _ _ _ _ _ q766 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q768 := Oom.fuse_cancel _ _ _ _ _ _ q649 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q769 := Oom.fuse_cancel _ _ _ _ _ _ q768 q161 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q770 := Oom.fuse_cancel _ _ _ _ _ _ q769 q274 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q771 := Oom.fuse_both _ _ _ _ _ _ q770 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q775 := fun (q772 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q274 (Oom.dot (Int.negSucc 0) q288 (Oom.dot (Int.ofNat 1) q289 Oom.dotZ))))) (q773 : Oom.Miss false (Oom.dot
         (Int.negSucc 0) Oom.dotU q275)) => And.left (@Oom.Laws.L_div_up q273 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q274 _ _ _ (@Oom.Order.step _ _ q289 q288 _ _ rfl) rfl) q772) q773
       have q776 := Oom.fuse_left _ _ _ _ _ _ q764 q289 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q777 := Oom.fuse_left _ _ _ _ _ _ q776 q288 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q778 := Oom.fuse_cancel _ _ _ _ _ _ q777 q274 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q779 := Oom.fuse_both _ _ _ _ _ _ q778 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q780 := Oom.fuse_left _ _ _ _ _ _ q649 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q781 := Oom.fuse_left _ _ _ _ _ _ q780 q161 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q782 := Oom.fuse_left _ _ _ _ _ _ q781 q289 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q783 := Oom.fuse_cancel _ _ _ _ _ _ q782 q288 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q784 := Oom.fuse_both _ _ _ _ _ _ q783 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q785 := Oom.fuse_cancel _ _ _ _ _ _ q38 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q786 := Oom.fuse_cancel _ _ _ _ _ _ q785 q161 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q787 := Oom.fuse_cancel _ _ _ _ _ _ q786 q289 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q788 := Oom.fuse_both _ _ _ _ _ _ q787 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q792 := fun (q789 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q289 (Oom.dot (Int.ofNat 1) q161 (Oom.dot (Int.ofNat 1) q313 Oom.dotZ))))) (q790 : Oom.Miss false (Oom.dot
         (Int.negSucc 0) Oom.dotU q290)) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q273)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q289 _ _ _ (@Oom.Order.step _ _ q313 q161 _ _ rfl) rfl) q789) q790
       have q793 := Oom.fuse_right _ _ _ _ _ _ q20 q162 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q794 := Oom.fuse_left _ _ _ _ _ _ q793 q313 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q795 := Oom.fuse_cancel _ _ _ _ _ _ q794 q161 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q796 := Oom.fuse_cancel _ _ _ _ _ _ q795 q289 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q797 := Oom.fuse_both _ _ _ _ _ _ q796 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q798 := Oom.fuse_neg _ _ _ _ _ _ q797 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q785 q313 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
         (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powTwo_up _ q272 (@Eq.refl ℕ q272))))
       have q799 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
       have q800 := Oom.fuse_right _ _ _ _ _ _ q799 q163 (Int.negSucc 999999999999999999) (Int.negSucc 49999999999999999) rfl
       have q801 := Oom.fuse_cancel _ _ _ _ _ _ q800 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q802 := Oom.fuse_both _ _ _ _ _ _ q801 Oom.dotU (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059) (Int.ofNat 0)
         (Int.negSucc 200000000000000000000000000000000000000000000000000000000000000000000002) q496
       have q803 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000) (Int.ofNat 1)
       have q804 := Oom.fuse_right _ _ _ _ _ _ q803 q117 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 49999999999999999999999999999999999999999999999999999) rfl
       have q805 := Oom.fuse_cancel _ _ _ _ _ _ q804 q163 (Int.negSucc 49999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q806 := @Eq.refl ℤ (Int.negSucc 200000000000000000000000000000000000000000000000000000000000000000000002)
       have q807 := Oom.fuse_both _ _ _ _ _ _ q805 Oom.dotU (Int.negSucc 200000000000000000000000000000000000000000000000000000000000000000000002) (Int.ofNat 0)
         (Int.negSucc 200000000000000000000000000000000000000000000000000000000000000000000002) q806
       have q808 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
       have q809 := @Eq.refl ℤ (Int.negSucc 49999999999999999999999999999999999999999999999999999999999999999999999)
       have q810 := Oom.fuse_right _ _ _ _ _ _ q808 q3 (Int.negSucc 999999999999999999) (Int.negSucc 49999999999999999999999999999999999999999999999999999999999999999999999) q809
       have q811 := Oom.fuse_cancel _ _ _ _ _ _ q810 q117 (Int.negSucc 49999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q812 := Oom.fuse_both _ _ _ _ _ _ q811 Oom.dotU (Int.negSucc 200000000000000000000000000000000000000000000000000000000000000000000002) (Int.ofNat 0)
         (Int.negSucc 200000000000000000000000000000000000000000000000000000000000000000000002) q806
       have q813 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000000)
         (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000003)
       have q814 := Oom.fuse_cancel _ _ _ _ _ _ q813 q3 (Int.negSucc 49999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q815 := @Eq.refl ℤ (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000002)
       have q816 := Oom.fuse_both _ _ _ _ _ _ q814 Oom.dotU (Int.negSucc 200000000000000000000000000000000000000000000000000000000000000000000002)
         (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q815
       have q817 := Oom.fuse_pos _ _ _ _ _ _ q816 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q334
       have q818 := Oom.fuse_pos _ _ _ _ _ _ q812 rfl rfl rfl true _ q817 q340
       have q819 := Oom.fuse_pos _ _ _ _ _ _ q807 rfl rfl rfl true _ q818 q380
       have q820 := Oom.fuse_pos _ _ _ _ _ _ q802 rfl rfl rfl true _ q819 q396
       have q821 := Oom.fuse_left _ _ _ _ _ _ q38 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q822 := Oom.fuse_cancel _ _ _ _ _ _ q821 q161 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q823 := Oom.fuse_both _ _ _ _ _ _ q822 Oom.dotU (Int.negSucc 0) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058)
         (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059) rfl
       have q824 := Oom.fuse_pos _ _ _ _ _ _ q823 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q820 q493
       have q825 := Oom.fuse_right _ _ _ _ _ _ q793 q161 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q826 := Oom.fuse_cancel _ _ _ _ _ _ q825 q289 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q827 := Oom.fuse_both _ _ _ _ _ _ q826 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q828 := Oom.fuse_neg _ _ _ _ _ _ q827 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q824
       have q829 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q792 q798 q828)
       have q830 := Oom.fuse_pos _ _ _ _ _ _ q788 rfl rfl rfl true _ Oom.miss_zero q829
       have q831 := Oom.fuse_pos _ _ _ _ _ _ q784 rfl rfl rfl true _ q830 (Oom.FM.Forward.toHolds _ _ q559)
       have q832 := Oom.fuse_neg _ _ _ _ _ _ q779 rfl rfl rfl false false q831
       have q833 := Oom.fuse_pos _ _ _ _ _ _ q601 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ q606 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q118 _ q612 (@Eq.refl Bool true)
         (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q4 _ q616 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q334) q340) q380) q396
       have q834 := Oom.fuse_pos _ _ _ _ _ _ q623 rfl rfl rfl true _ q833 q493
       have q835 := Oom.fuse_cancel _ _ _ _ _ _ q764 q274 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q836 := Oom.fuse_both _ _ _ _ _ _ q835 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q837 := Oom.fuse_neg _ _ _ _ _ _ q836 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q834
       have q838 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q775 q832 q837)
       have q839 := Oom.fuse_pos _ _ _ _ _ _ q771 rfl rfl rfl true _ Oom.miss_zero q838
       have q840 := Oom.fuse_neg _ _ _ _ _ _ q767 rfl rfl rfl false false q839
       have q841 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q235 (Oom.dot (Int.ofNat 1) q274 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Scale.P_eq c))) q840
       have q842 := Oom.fuse_pos _ _ _ _ _ _ q747 rfl rfl rfl true _ q762 (Oom.FM.Forward.toHolds _ _ q841)
       have q843 := Oom.fuse_neg _ _ _ _ _ _ q741 rfl rfl rfl false false q842
       have q844 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 4)
       have q845 := Oom.fuse_left _ _ _ _ _ _ q844 q3 (Int.ofNat 4) (Int.ofNat 1) rfl
       have q846 := Oom.fuse_right _ _ _ _ _ _ q845 q117 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 250000000000000000249999999999999999999999999999999999) rfl
       have q847 := Oom.fuse_cancel _ _ _ _ _ _ q846 q163 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q848 := Oom.fuse_both _ _ _ _ _ _ q847 Oom.dotU (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059) (Int.ofNat 0)
         (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000014) rfl
       have q849 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000250000000000000000000000000000000000) (Int.ofNat 1)
       have q850 := @Eq.refl ℤ (Int.negSucc 250000000000000000249999999999999999999999999999999999999999999999999998)
       have q851 := Oom.fuse_both _ _ _ _ _ _ q849 q3 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 250000000000000000249999999999999999999999999999999999999999999999999998) q850
       have q852 := Oom.fuse_cancel _ _ _ _ _ _ q851 q117 (Int.negSucc 250000000000000000249999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q853 := Oom.fuse_both _ _ _ _ _ _ q852 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000014) (Int.ofNat 0)
         (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000014) q611
       have q854 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000249999999999999999999999999999999999999999999999999999)
         (Int.ofNat 250000000000000000249999999999999999999999999999999999999999999999999999000000000000000001000000000000000000000000000000000000000000000000000000000000000000000015)
       have q855 := Oom.fuse_cancel _ _ _ _ _ _ q854 q3 (Int.negSucc 250000000000000000249999999999999999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q856 := @Eq.refl ℤ (Int.negSucc 250000000000000000249999999999999999999999999999999999999999999999999999000000000000000001000000000000000000000000000000000000000000000000000000000000000000000014)
       have q857 := Oom.fuse_both _ _ _ _ _ _ q855 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000014)
         (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q856
       have q858 := Oom.fuse_pos _ _ _ _ _ _ q857 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q334
       have q859 := Oom.fuse_pos _ _ _ _ _ _ q853 rfl rfl rfl true _ q858 q340
       have q860 := Oom.fuse_pos _ _ _ _ _ _ q848 rfl rfl rfl true _ q859 q380
       have q861 := Oom.fuse_both _ _ _ _ _ _ q189 q163 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
       have q862 := Oom.fuse_cancel _ _ _ _ _ _ q861 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q863 := Oom.fuse_both _ _ _ _ _ _ q862 Oom.dotU (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059) (Int.ofNat 0)
         (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059) q496
       have q864 := Oom.fuse_pos _ _ _ _ _ _ q863 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q860 q396
       have q865 := Oom.fuse_cancel _ _ _ _ _ _ q191 q161 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q866 := Oom.fuse_both _ _ _ _ _ _ q865 Oom.dotU (Int.negSucc 0) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058)
         (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059) q496
       have q867 := Oom.fuse_pos _ _ _ _ _ _ q866 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q864 q493
       have q868 := Oom.fuse_cancel _ _ _ _ _ _ q727 q230 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q869 := Oom.fuse_both _ _ _ _ _ _ q868 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q870 := Oom.fuse_neg _ _ _ _ _ _ q869 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q867
       have q871 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q735 q843 q870)
       have q872 := Oom.fuse_cancel _ _ _ _ _ _ q721 q230 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q873 := Oom.fuse_both _ _ _ _ _ _ q872 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q874 := Oom.fuse_pos _ _ _ _ _ _ q873 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q871
       have q875 := Oom.fuse_neg _ _ _ _ _ _ q730 rfl rfl rfl false false q874
       have q876 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q214 (Oom.dot (Int.ofNat 1) q230 Oom.dotZ)))) _ q724 q875
       have q877 := Oom.fuse_pos _ _ _ _ _ _ q723 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q876)
       let q879 := Oom.L (2 ^ c.dH)
       have q881 := fun (q878 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) q879 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.H_eq c)))
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q879 _ _ _ rfl) q878)
       have q882 := Oom.fuse_right _ _ _ _ _ _ q20 q117 (Int.negSucc 9999999999999999999) (Int.ofNat 10000000000000000000) rfl
       have q883 := Oom.fuse_left _ _ _ _ _ _ q882 q879 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q884 := Oom.fuse_cancel _ _ _ _ _ _ q883 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q885 := Oom.fuse_both _ _ _ _ _ _ q884 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       let q887 := Oom.V (10 * c.dJ)
       have q889 := fun (q886 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dH) (Oom.dot (Int.negSucc 0) q887 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.dH_eq c)))
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q887 _ _ _ rfl) q886)
       have q890 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
       have q891 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10)
       have q892 := Oom.fuse_right _ _ _ _ _ _ q891 q117 (Int.negSucc 9999999999999999999) (Int.ofNat 1000000000000000000) rfl
       have q893 := Oom.fuse_left _ _ _ _ _ _ q892 q351 (Int.negSucc 9) (Int.negSucc 0) rfl
       have q894 := Oom.fuse_cancel _ _ _ _ _ _ q893 q887 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q895 := Oom.fuse_both _ _ _ _ _ _ q894 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q896 := Oom.fuse_neg _ _ _ _ _ _ q895 rfl rfl rfl false false q372
       have q897 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q887 (Oom.dot (Int.negSucc 9) q351 Oom.dotZ)))) _ q890 q896
       have q898 := Oom.fuse_cancel _ _ _ _ _ _ q38 q117 (Int.ofNat 10000000000000000000) (Int.negSucc 9999999999999999999) rfl
       have q899 := Oom.fuse_cancel _ _ _ _ _ _ q898 q887 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q900 := Oom.fuse_both _ _ _ _ _ _ q899 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q901 := Oom.fuse_pos _ _ _ _ _ _ q900 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q897)
       have q902 := Oom.fuse_left _ _ _ _ _ _ q882 q887 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q903 := Oom.fuse_cancel _ _ _ _ _ _ q902 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q904 := Oom.fuse_both _ _ _ _ _ _ q903 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q905 := Oom.fuse_neg _ _ _ _ _ _ q904 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q901
       have q906 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q889 q905)
       have q907 := Oom.fuse_cancel _ _ _ _ _ _ q898 (Oom.V c.dH) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q908 := Oom.fuse_both _ _ _ _ _ _ q907 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q909 := Oom.fuse_pos _ _ _ _ _ _ q908 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q906
       have q910 := Oom.fuse_left _ _ _ _ _ _ q882 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q911 := Oom.fuse_cancel _ _ _ _ _ _ q910 q879 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q912 := Oom.fuse_both _ _ _ _ _ _ q911 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q913 := Oom.fuse_neg _ _ _ _ _ _ q912 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q909
       have q914 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q879 (Oom.dot (Int.negSucc 0) (Oom.V c.dH) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH))) q913
       have q915 := Oom.fuse_cancel _ _ _ _ _ _ q898 q879 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q916 := Oom.fuse_both _ _ _ _ _ _ q915 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q917 := Oom.fuse_pos _ _ _ _ _ _ q916 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q914)
       have q918 := Oom.fuse_neg _ _ _ _ _ _ q885 rfl rfl rfl false false q917
       have q919 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q881 q918)
       have q920 := Oom.fuse_pos _ _ _ _ _ _ q718 rfl rfl rfl true _ q877 q919
       have q921 := Oom.fuse_neg _ _ _ _ _ _ q711 rfl rfl rfl false false q920
       have q922 := Oom.fuse_left _ _ _ _ _ _ q189 q117 (Int.ofNat 10000000000000000000) (Int.ofNat 10000000000000000000) rfl
       have q923 := Oom.fuse_left _ _ _ _ _ _ q922 q163 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q924 := Oom.fuse_left _ _ _ _ _ _ q923 q162 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q925 := Oom.fuse_cancel _ _ _ _ _ _ q924 q161 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q926 := Oom.fuse_both _ _ _ _ _ _ q925 Oom.dotU (Int.negSucc 0) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058)
         (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059) rfl
       have q927 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000249999999999999997500000000000000000) (Int.ofNat 1)
       have q928 := @Eq.refl ℤ (Int.negSucc 250000000000000000249999999999999997499999999999999999999999999999999998)
       have q929 := Oom.fuse_both _ _ _ _ _ _ q927 q3 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 250000000000000000249999999999999997499999999999999999999999999999999998) q928
       have q930 := Oom.fuse_cancel _ _ _ _ _ _ q929 q117 (Int.negSucc 250000000000000000249999999999999997499999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q931 := Oom.fuse_both _ _ _ _ _ _ q930 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000014) (Int.ofNat 0)
         (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000014) q611
       have q932 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000249999999999999997499999999999999999999999999999999999)
         (Int.ofNat 250000000000000000249999999999999997499999999999999999999999999999999999000000000000000001000000000000000000000000000000000000000000000000000000000000000000000015)
       have q933 := Oom.fuse_cancel _ _ _ _ _ _ q932 q3 (Int.negSucc 250000000000000000249999999999999997499999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q934 := @Eq.refl ℤ (Int.negSucc 250000000000000000249999999999999997499999999999999999999999999999999999000000000000000001000000000000000000000000000000000000000000000000000000000000000000000014)
       have q935 := Oom.fuse_both _ _ _ _ _ _ q933 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000014)
         (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q934
       have q936 := Oom.fuse_pos _ _ _ _ _ _ q935 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q334
       have q937 := Oom.fuse_pos _ _ _ _ _ _ q931 rfl rfl rfl true _ q936 q340
       have q938 := Oom.fuse_both _ _ _ _ _ _ q845 q117 (Int.ofNat 10000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 250000000000000000249999999999999997499999999999999999) rfl
       have q939 := Oom.fuse_cancel _ _ _ _ _ _ q938 q163 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q940 := Oom.fuse_both _ _ _ _ _ _ q939 Oom.dotU (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059) (Int.ofNat 0)
         (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000014) q496
       have q941 := Oom.fuse_pos _ _ _ _ _ _ q940 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q937 q380
       have q942 := Oom.fuse_both _ _ _ _ _ _ q922 q163 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
       have q943 := Oom.fuse_cancel _ _ _ _ _ _ q942 q162 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q944 := Oom.fuse_both _ _ _ _ _ _ q943 Oom.dotU (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059) (Int.ofNat 0)
         (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059) q496
       have q945 := Oom.fuse_pos _ _ _ _ _ _ q944 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q941 q396
       have q946 := Oom.fuse_pos _ _ _ _ _ _ q926 rfl rfl rfl true _ q945 q493
       have q947 := Oom.fuse_cancel _ _ _ _ _ _ q707 q679 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q948 := Oom.fuse_both _ _ _ _ _ _ q947 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q949 := Oom.fuse_neg _ _ _ _ _ _ q948 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q946
       have q950 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q703 q921 q949)
       have q951 := Oom.fuse_pos _ _ _ _ _ _ q699 rfl rfl rfl true _ Oom.miss_zero q950
       have q952 := Oom.fuse_right _ _ _ _ _ _ q20 q117 (Int.ofNat 1000000000) (Int.negSucc 999999999) rfl
       let q953 := Oom.V q675
       have q954 := Oom.fuse_left _ _ _ _ _ _ q952 q953 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q955 := Oom.fuse_cancel _ _ _ _ _ _ q954 q678 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q956 := Oom.fuse_both _ _ _ _ _ _ q955 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q957 := Oom.fuse_cancel _ _ _ _ _ _ q38 q117 (Int.negSucc 999999999) (Int.ofNat 1000000000) rfl
       have q958 := Oom.fuse_cancel _ _ _ _ _ _ q957 q953 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q959 := Oom.fuse_both _ _ _ _ _ _ q958 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q960 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ q675) _ (shield_eq 1000000000)
       have q961 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q953 (Oom.dot (Int.ofNat 1000000000) q117 Oom.dotZ))) q960
       have q962 := Oom.fuse_pos _ _ _ _ _ _ q959 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q961
       have q963 := Oom.fuse_neg _ _ _ _ _ _ q956 rfl rfl rfl false false q962
       have q964 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q678 (Oom.dot (Int.ofNat 1) q953 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q676)) q963
       have q965 := Oom.fuse_pos _ _ _ _ _ _ q693 rfl rfl rfl true _ q951 (Oom.FM.Forward.toHolds _ _ q964)
       have q966 := Oom.fuse_neg _ _ _ _ _ _ q686 rfl rfl rfl false false q965
       have q967 := Oom.fuse_left _ _ _ _ _ _ q189 q117 (Int.ofNat 9999999999000000000) (Int.ofNat 9999999999000000000) rfl
       have q968 := Oom.fuse_left _ _ _ _ _ _ q967 q163 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q969 := Oom.fuse_left _ _ _ _ _ _ q968 q162 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q970 := Oom.fuse_cancel _ _ _ _ _ _ q969 q161 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q971 := Oom.fuse_both _ _ _ _ _ _ q970 Oom.dotU (Int.negSucc 0) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058)
         (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059) rfl
       have q972 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000249999999999999997500000000250000000) (Int.ofNat 1)
       have q973 := @Eq.refl ℤ (Int.negSucc 250000000000000000249999999999999997500000000249999999999999999999999998)
       have q974 := Oom.fuse_both _ _ _ _ _ _ q972 q3 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 250000000000000000249999999999999997500000000249999999999999999999999998) q973
       have q975 := Oom.fuse_cancel _ _ _ _ _ _ q974 q117 (Int.negSucc 250000000000000000249999999999999997500000000249999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q976 := Oom.fuse_both _ _ _ _ _ _ q975 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000014) (Int.ofNat 0)
         (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000014) q611
       have q977 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000249999999999999997500000000249999999999999999999999999)
         (Int.ofNat 250000000000000000249999999999999997500000000249999999999999999999999999000000000000000001000000000000000000000000000000000000000000000000000000000000000000000015)
       have q978 := Oom.fuse_cancel _ _ _ _ _ _ q977 q3 (Int.negSucc 250000000000000000249999999999999997500000000249999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q979 := @Eq.refl ℤ (Int.negSucc 250000000000000000249999999999999997500000000249999999999999999999999999000000000000000001000000000000000000000000000000000000000000000000000000000000000000000014)
       have q980 := Oom.fuse_both _ _ _ _ _ _ q978 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000014)
         (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q979
       have q981 := Oom.fuse_pos _ _ _ _ _ _ q980 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q334
       have q982 := Oom.fuse_pos _ _ _ _ _ _ q976 rfl rfl rfl true _ q981 q340
       have q983 := Oom.fuse_both _ _ _ _ _ _ q845 q117 (Int.ofNat 9999999999000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 250000000000000000249999999999999997500000000249999999) rfl
       have q984 := Oom.fuse_cancel _ _ _ _ _ _ q983 q163 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q985 := Oom.fuse_both _ _ _ _ _ _ q984 Oom.dotU (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059) (Int.ofNat 0)
         (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000014) q496
       have q986 := Oom.fuse_pos _ _ _ _ _ _ q985 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q982 q380
       have q987 := Oom.fuse_both _ _ _ _ _ _ q967 q163 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
       have q988 := Oom.fuse_cancel _ _ _ _ _ _ q987 q162 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q989 := Oom.fuse_both _ _ _ _ _ _ q988 Oom.dotU (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059) (Int.ofNat 0)
         (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059) q496
       have q990 := Oom.fuse_pos _ _ _ _ _ _ q989 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q986 q396
       have q991 := Oom.fuse_pos _ _ _ _ _ _ q971 rfl rfl rfl true _ q990 q493
       have q992 := Oom.fuse_cancel _ _ _ _ _ _ q669 q677 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q993 := Oom.fuse_both _ _ _ _ _ _ q992 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q994 := Oom.fuse_neg _ _ _ _ _ _ q993 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q991
       have q995 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q682 q966 q994)
       have q996 := Oom.fuse_cancel _ _ _ _ _ _ q652 q161 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q997 := Oom.fuse_cancel _ _ _ _ _ _ q996 q677 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q998 := Oom.fuse_both _ _ _ _ _ _ q997 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q999 := Oom.fuse_pos _ _ _ _ _ _ q998 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q995
       have q1000 := Oom.fuse_left _ _ _ _ _ _ q669 q677 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1001 := Oom.fuse_cancel _ _ _ _ _ _ q1000 q670 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1002 := Oom.fuse_both _ _ _ _ _ _ q1001 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1003 := Oom.fuse_neg _ _ _ _ _ _ q1002 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q999
       have q1004 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q670 (Oom.dot (Int.ofNat 1) q677 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1003
       have q1005 := Oom.fuse_cancel _ _ _ _ _ _ q996 q670 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1006 := Oom.fuse_both _ _ _ _ _ _ q1005 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1007 := Oom.fuse_pos _ _ _ _ _ _ q1006 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1004)
       have q1008 := Oom.fuse_neg _ _ _ _ _ _ q673 rfl rfl rfl false false q1007
       have q1009 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q658 (Oom.dot (Int.ofNat 1) q670 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q668) q1008
       have q1010 := Oom.fuse_cancel _ _ _ _ _ _ q996 q658 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1011 := Oom.fuse_both _ _ _ _ _ _ q1010 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1012 := Oom.fuse_pos _ _ _ _ _ _ q1011 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1009)
       have q1013 := Oom.fuse_neg _ _ _ _ _ _ q667 rfl rfl rfl false false q1012
       have q1014 := Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ np))
       have q1015 := Oom.fuse_cancel _ _ _ _ _ _ q969 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1016 := Oom.fuse_both _ _ _ _ _ _ q1015 Oom.dotU (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059) (Int.ofNat 0)
         (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059) q496
       have q1017 := Oom.fuse_pos _ _ _ _ _ _ q1016 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q990 q1014
       have q1018 := Oom.fuse_left _ _ _ _ _ _ q969 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1019 := Oom.fuse_cancel _ _ _ _ _ _ q1018 q161 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1020 := Oom.fuse_both _ _ _ _ _ _ q1019 Oom.dotU (Int.negSucc 0) (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000058)
         (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000059) q496
       have q1021 := Oom.fuse_pos _ _ _ _ _ _ q1020 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1017 q493
       have q1022 := Oom.fuse_cancel _ _ _ _ _ _ q644 q645 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1023 := Oom.fuse_both _ _ _ _ _ _ q1022 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1024 := Oom.fuse_neg _ _ _ _ _ _ q1023 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1021
       have q1025 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q662 q1013 q1024)
       have q1026 := Oom.fuse_pos _ _ _ _ _ _ q656 rfl rfl rfl true _ Oom.miss_zero q1025
       have q1027 := Oom.fuse_neg _ _ _ _ _ _ q648 rfl rfl rfl false false q1026
       have q1028 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q160 (Oom.dot (Int.ofNat 1) q645 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Sound.width_le hv)) q1027
       let q1030 := Oom.L c.p
       let q1031 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1030 (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ))
       have q1037 := Oom.fuse_left _ _ _ _ _ _ q38 q117 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1038 := Oom.fuse_right _ _ _ _ _ _ q1037 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1039 := Oom.fuse_cancel _ _ _ _ _ _ q1038 q1030 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1040 := Oom.fuse_both _ _ _ _ _ _ q1039 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1043 := fun (q1029 : Oom.Miss false q1031 → False) (q1032 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1030 (Oom.dot (Int.ofNat 1) q117 Oom.dotZ))) → False) (q1033 : Oom.Miss false (Oom.dot
         (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L n) (Oom.dot (Int.ofNat 1) q117 Oom.dotZ)))) => have q1035 := (fun (q1034 : Oom.Miss false q1031) => q1029 q1034 :); have q1042 := (fun (q1036 : Oom.Holds false q1031) =>
         have q1041 := (Oom.fuse_pos _ _ _ _ _ _ q1040 rfl rfl rfl false _ q1033 q1036 :); (q1032 q1041 :) :); (Oom.pivot _ _ q1035 q1042 :)
       have q1046 := fun (q1044 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1030 (Oom.dot (Int.negSucc 0) (Oom.L (n + l)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ fits (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ _ q1030 _ _ rfl) q1044)
       have q1047 := Oom.fuse_right _ _ _ _ _ _ q20 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1048 := Oom.fuse_left _ _ _ _ _ _ q1047 (Oom.L (n + l)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1049 := Oom.fuse_cancel _ _ _ _ _ _ q1048 q1030 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1050 := Oom.fuse_both _ _ _ _ _ _ q1049 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1051 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (n + l)))
       have q1052 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (n + l)) (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ))) q1051
       have q1053 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1054 := Oom.fuse_cancel _ _ _ _ _ _ q1053 (Oom.L (n + l)) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1055 := Oom.fuse_both _ _ _ _ _ _ q1054 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1056 := Oom.fuse_pos _ _ _ _ _ _ q1055 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1052
       have q1057 := Oom.fuse_neg _ _ _ _ _ _ q1050 rfl rfl rfl false false q1056
       have q1058 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
       have q1059 := Oom.fuse_right _ _ _ _ _ _ q20 q117 (Int.ofNat 1) (Int.negSucc 0) rfl
       let q1060 := Oom.L (2 ^ c.dp)
       have q1061 := Oom.fuse_left _ _ _ _ _ _ q1059 q1060 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1062 := Oom.fuse_cancel _ _ _ _ _ _ q1061 q1030 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1063 := Oom.fuse_both _ _ _ _ _ _ q1062 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1064 := Oom.fuse_cancel _ _ _ _ _ _ q38 q117 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1065 := Oom.fuse_cancel _ _ _ _ _ _ q1064 q1060 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1066 := Oom.fuse_both _ _ _ _ _ _ q1065 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1067 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1060 (Oom.dot (Int.ofNat 1) q117 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
       have q1068 := Oom.fuse_pos _ _ _ _ _ _ q1066 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1067
       have q1069 := Oom.fuse_neg _ _ _ _ _ _ q1063 rfl rfl rfl false false q1068
       have q1070 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1030 (Oom.dot (Int.ofNat 1) q1060 Oom.dotZ)))) _ q1058 q1069
       have q1071 := Oom.combine _ _ _ q1043 (Oom.FM.Forward.lift1 _ _ q1046 q1057) q1070
       have q1075 := fun (q1 : Nat.lt c.E (Nat.clog 2 (Nat.card v.Seed))) => have q216 := (fun (q213 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q183 (Oom.dot (Int.negSucc 0) q214 Oom.dotZ)))) => And.left
         (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q214 q183 _ _ rfl) q213) :); have q638 := (Oom.combine _ _ _ q199 q212 (Oom.FM.Forward.lift1 _ _ q216 q637) :); have q1072 := (Oom.combine _ _ _ q158
         (Oom.combine _ _ _ q181 q638 q1028) q1071 :); have q1073 := (Oom.combine _ _ _ q130 (Oom.FM.Forward.lift1 _ _ q134 q144) q1072 :); (Oom.combine _ _ _ q15 (Oom.FM.Forward.lift1 _ _ q19 q115) q1073 :)
       exact Nat.le_of_not_gt q1075)
    have hb : Nat.clog 2 (Nat.card v.Secret) ≤ c.E := by
      (set_option backward.isDefEq.respectTransparency false in
       let q3 := Oom.V c.M
       let q4 := Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q3 Oom.dotZ)
       have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 11999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.ofNat 11999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999999999999999999)
       have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 q3 (Int.negSucc 11999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q10 := @Eq.refl ℤ (Int.negSucc 11999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998999999999999999998)
       have q11 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q10
       have q15 := fun (q2 : Oom.Miss false q4 → False) (q5 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
         (Int.negSucc 11999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998) q3 Oom.dotZ)) → False) => have q13 := (fun (q7 : Oom.Holds false q4) => have q12 := (Oom.fuse_pos _ _ _ _ _ _ q11
         (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q7 :); (q5 q12 :) :); (Oom.pivot _ _ (fun (q6 : Oom.Miss false q4) => q2 q6) q13 :)
       have q18 := fun (q16 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q3 _ _ rfl) q16)
       have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
       have q20 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q22 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
       have q23 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
       have q24 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q23)
       have q25 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
       have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
       have q28 := Oom.fuse_pos _ _ _ _ _ _ q27 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q24
       have q29 := Oom.fuse_neg _ _ _ _ _ _ q22 rfl rfl rfl false false q28
       let q31 := Oom.L c.M
       let q32 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q31 (Oom.dot (Int.negSucc 11999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q3 Oom.dotZ))
       have q37 := Oom.fuse_both _ _ _ _ _ _ q25 q3 (Int.ofNat 1) (Int.negSucc 11999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.negSucc 11999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998) rfl
       have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 q31 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q43 := fun (q30 : Oom.Miss true q32 → False) (q33 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q31 (Oom.dot (Int.ofNat 1) q3 Oom.dotZ))) → False) (q34 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU
         (Oom.dot (Int.negSucc 11999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998) q3 Oom.dotZ))) => have q41 := (fun (q36 : Oom.Holds true q32) => have q40 := (Oom.fuse_pos _ _ _ _ _ _ q39
         (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q34 q36 :); (q33 q40 :) :); (Oom.pivot _ _ (fun (q35 : Oom.Miss true q32) => q30 q35) q41 :)
       let q45 := Oom.V c.S
       let q46 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q45 (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q3 Oom.dotZ))
       let q48 := Oom.dot (Int.ofNat 1) q31 Oom.dotZ
       have q52 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 12000000000000000000) (Int.ofNat 1)
       have q53 := Oom.fuse_right _ _ _ _ _ _ q52 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.negSucc 11999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
       have q54 := Oom.fuse_left _ _ _ _ _ _ q53 q31 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 q45 (Int.negSucc 11999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
       have q60 := fun (q44 : Oom.Miss false q46 → False) (q47 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 11999999999999999999) q45 q48)) → False) (q49 : Oom.Miss true q32) => have q58 := (fun
         (q51 : Oom.Holds false q46) => have q57 := (Oom.fuse_pos _ _ _ _ _ _ q56 rfl rfl rfl true _ q49 q51 :); (q47 q57 :) :); (Oom.pivot _ _ (fun (q50 : Oom.Miss false q46) => q44 q50) q58 :)
       let q62 := Oom.V (shield 1000000000000000000 * c.dS)
       have q64 := fun (q61 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q45 (Oom.dot (Int.negSucc 0) q62 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q62 q45 _ _ rfl) q61)
       have q65 := Oom.fuse_right _ _ _ _ _ _ q19 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
       have q66 := Oom.fuse_left _ _ _ _ _ _ q65 q62 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 q45 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q69 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
       have q70 := Oom.fuse_right _ _ _ _ _ _ q69 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
       let q71 := Oom.V c.dS
       have q72 := Oom.fuse_left _ _ _ _ _ _ q70 q71 (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
       have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 q62 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       let q76 := Oom.V (shield 1000000000000000000 * c.R)
       have q78 := fun (q75 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q71 (Oom.dot (Int.negSucc 0) q76 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q76 q71 _ _ rfl) q75)
       have q79 := Oom.fuse_right _ _ _ _ _ _ q19 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
       have q80 := Oom.fuse_left _ _ _ _ _ _ q79 q76 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 q71 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q83 := Oom.fuse_right _ _ _ _ _ _ q69 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
       have q84 := Oom.fuse_left _ _ _ _ _ _ q83 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
       have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q76 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       let q88 := Oom.V (shield 1000000000000000000 * c.R0)
       have q90 := fun (q87 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q88 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q88 _ _ _ rfl) q87)
       have q91 := Oom.fuse_right _ _ _ _ _ _ q19 q3 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
       have q92 := Oom.fuse_left _ _ _ _ _ _ q91 q88 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q93 := Oom.fuse_cancel _ _ _ _ _ _ q92 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q95 := Oom.fuse_right _ _ _ _ _ _ q69 q3 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
       have q96 := Oom.fuse_left _ _ _ _ _ _ q95 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
       have q97 := Oom.fuse_cancel _ _ _ _ _ _ q96 q88 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       let q100 := Oom.V (shield 1000000000000000000 * c.M)
       have q102 := fun (q99 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q100 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q100 _ _ _ rfl) q99)
       have q103 := Oom.fuse_right _ _ _ _ _ _ q19 q3 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
       have q104 := Oom.fuse_left _ _ _ _ _ _ q103 q100 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q107 := Oom.fuse_cancel _ _ _ _ _ _ q25 q3 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
       have q108 := Oom.fuse_cancel _ _ _ _ _ _ q107 q100 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q110 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q100 (Oom.dot (Int.negSucc 999999999999999999) q3 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (shield_eq 1000000000000000000))
       have q111 := Oom.fuse_pos _ _ _ _ _ _ q109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q110
       have q112 := Oom.fuse_neg _ _ _ _ _ _ q106 rfl rfl rfl false false q111
       have q113 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q102 q112)
       have q114 := Oom.fuse_cancel _ _ _ _ _ _ q107 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q116 := Oom.fuse_pos _ _ _ _ _ _ q115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q113
       have q117 := Oom.fuse_neg _ _ _ _ _ _ q98 rfl rfl rfl false false q116
       have q118 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q88 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (shield_eq 1000000000000000000)) q117
       have q119 := Oom.fuse_cancel _ _ _ _ _ _ q25 q3 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
       have q120 := Oom.fuse_cancel _ _ _ _ _ _ q119 q88 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q121 := Oom.fuse_both _ _ _ _ _ _ q120 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q122 := Oom.fuse_pos _ _ _ _ _ _ q121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q118)
       have q123 := Oom.fuse_neg _ _ _ _ _ _ q94 rfl rfl rfl false false q122
       have q124 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q90 q123)
       have q125 := Oom.fuse_cancel _ _ _ _ _ _ q119 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q126 := Oom.fuse_both _ _ _ _ _ _ q125 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q127 := Oom.fuse_pos _ _ _ _ _ _ q126 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q124
       have q128 := Oom.fuse_neg _ _ _ _ _ _ q86 rfl rfl rfl false false q127
       have q129 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q76 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (shield_eq 1000000000000000000)) q128
       have q130 := Oom.fuse_cancel _ _ _ _ _ _ q25 q3 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
       have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 q76 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q133 := Oom.fuse_pos _ _ _ _ _ _ q132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q129)
       have q134 := Oom.fuse_neg _ _ _ _ _ _ q82 rfl rfl rfl false false q133
       have q135 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q78 q134)
       have q136 := Oom.fuse_cancel _ _ _ _ _ _ q130 q71 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q138 := Oom.fuse_pos _ _ _ _ _ _ q137 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q135
       have q139 := Oom.fuse_neg _ _ _ _ _ _ q74 rfl rfl rfl false false q138
       have q140 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q62 (Oom.dot (Int.negSucc 999999999999999999) q71 Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (shield_eq 1000000000000000000)) q139
       have q141 := Oom.fuse_cancel _ _ _ _ _ _ q25 q3 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
       have q142 := Oom.fuse_cancel _ _ _ _ _ _ q141 q62 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q144 := Oom.fuse_pos _ _ _ _ _ _ q143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q140)
       have q145 := Oom.fuse_neg _ _ _ _ _ _ q68 rfl rfl rfl false false q144
       let q147 := Oom.V c.dp
       let q148 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q147 (Oom.dot (Int.negSucc 999999999999999999) q45 Oom.dotZ))
       have q153 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 12) (Int.ofNat 1)
       have q154 := Oom.fuse_left _ _ _ _ _ _ q153 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q155 := Oom.fuse_right _ _ _ _ _ _ q154 q45 (Int.negSucc 999999999999999999) (Int.negSucc 11999999999999999999) rfl
       have q156 := Oom.fuse_cancel _ _ _ _ _ _ q155 q147 (Int.negSucc 11) (Int.ofNat 1) rfl
       have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
       have q161 := fun (q146 : Oom.Miss false q148 → False) (q149 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 11) q147 q48)) → False) (q150 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
         (Int.negSucc 11999999999999999999) q45 q48))) => have q159 := (fun (q152 : Oom.Holds false q148) => have q158 := (Oom.fuse_pos _ _ _ _ _ _ q157 rfl rfl rfl true _ q150 q152 :); (q149 q158 :) :);
         (Oom.pivot _ _ (fun (q151 : Oom.Miss false q148) => q146 q151) q159 :)
       let q163 := Oom.V (shield 1000000000000000000 * c.S)
       have q165 := fun (q162 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q147 (Oom.dot (Int.negSucc 0) q163 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q163 q147 _ _ rfl) q162)
       have q166 := Oom.fuse_right _ _ _ _ _ _ q19 q45 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
       have q167 := Oom.fuse_left _ _ _ _ _ _ q166 q163 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 q147 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q170 := Oom.fuse_cancel _ _ _ _ _ _ q25 q45 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
       have q171 := Oom.fuse_cancel _ _ _ _ _ _ q170 q163 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q173 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q163 (Oom.dot (Int.negSucc 999999999999999999) q45 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (shield_eq 1000000000000000000))
       have q174 := Oom.fuse_pos _ _ _ _ _ _ q172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q173
       have q175 := Oom.fuse_neg _ _ _ _ _ _ q169 rfl rfl rfl false false q174
       let q177 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L n) (Oom.dot (Int.negSucc 12) q147 q48))
       have q182 := Oom.fuse_right _ _ _ _ _ _ q25 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q183 := Oom.fuse_both _ _ _ _ _ _ q182 q147 (Int.ofNat 1) (Int.negSucc 12) (Int.negSucc 11) rfl
       have q184 := Oom.fuse_cancel _ _ _ _ _ _ q183 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q185 := Oom.fuse_both _ _ _ _ _ _ q184 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q189 := fun (q176 : Oom.Miss true q177 → False) (q178 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L n) (Oom.dot (Int.ofNat 1) q147 Oom.dotZ))) → False) (q179 : Oom.Miss true (Oom.dot
         (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 11) q147 q48))) => have q187 := (fun (q181 : Oom.Holds true q177) => have q186 := (Oom.fuse_pos _ _ _ _ _ _ q185 rfl rfl rfl false _ q179 q181 :); (q178 q186 :) :);
         (Oom.pivot _ _ (fun (q180 : Oom.Miss true q177) => q176 q180) q187 :)
       let q191 := Oom.L (2 ^ c.dp)
       let q192 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q191 (Oom.dot (Int.negSucc 0) q147 Oom.dotZ))
       let q194 := Oom.dot (Int.ofNat 1) (Oom.L n) q48
       have q198 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 13) (Int.ofNat 1)
       have q199 := Oom.fuse_left _ _ _ _ _ _ q198 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q200 := Oom.fuse_right _ _ _ _ _ _ q199 q147 (Int.negSucc 0) (Int.negSucc 12) rfl
       have q201 := Oom.fuse_left _ _ _ _ _ _ q200 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q202 := Oom.fuse_cancel _ _ _ _ _ _ q201 q191 (Int.negSucc 12) (Int.ofNat 1) rfl
       have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
       have q207 := fun (q190 : Oom.Miss false q192 → False) (q193 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 12) q191 q194)) → False) (q195 : Oom.Miss true q177) => have q205 := (fun
         (q197 : Oom.Holds false q192) => have q204 := (Oom.fuse_pos _ _ _ _ _ _ q203 rfl rfl rfl true _ q195 q197 :); (q193 q204 :) :); (Oom.pivot _ _ (fun (q196 : Oom.Miss false q192) => q190 q196) q205 :)
       let q209 := Oom.L c.p
       let q210 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q209 (Oom.dot (Int.negSucc 0) q191 Oom.dotZ))
       have q215 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q216 := Oom.fuse_right _ _ _ _ _ _ q215 q191 (Int.negSucc 0) (Int.negSucc 12) rfl
       have q217 := Oom.fuse_cancel _ _ _ _ _ _ q216 q209 (Int.negSucc 12) (Int.ofNat 1) rfl
       have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q222 := fun (q208 : Oom.Miss false q210 → False) (q211 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 12) q209 q194)) → False) (q212 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
         (Int.negSucc 12) q191 q194))) => have q220 := (fun (q214 : Oom.Holds false q210) => have q219 := (Oom.fuse_pos _ _ _ _ _ _ q218 rfl rfl rfl true _ q212 q214 :); (q211 q219 :) :);
         (Oom.pivot _ _ (fun (q213 : Oom.Miss false q210) => q208 q213) q220 :)
       have q225 := fun (q223 : Oom.Miss false q210) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q191 q209 _ _ rfl) q223)
       let q227 := Oom.L (Tape.fee v.tape)
       let q228 := Oom.L c.h
       let q229 := Oom.V c.h
       let q230 := Oom.V c.dT
       let q231 := Oom.dot (Int.negSucc 0) q228 (Oom.dot (Int.negSucc 0) q229 (Oom.dot (Int.negSucc 0) q230 (Oom.dot (Int.ofNat 4) q45 Oom.dotZ)))
       let q232 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q227 q231)
       have q237 := Oom.fuse_left _ _ _ _ _ _ q25 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q238 := Oom.fuse_cancel _ _ _ _ _ _ q237 q45 (Int.negSucc 3) (Int.ofNat 4) rfl
       have q239 := Oom.fuse_cancel _ _ _ _ _ _ q238 q230 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q240 := Oom.fuse_cancel _ _ _ _ _ _ q239 q229 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q241 := Oom.fuse_left _ _ _ _ _ _ q240 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q242 := Oom.fuse_left _ _ _ _ _ _ q241 q209 (Int.negSucc 12) (Int.negSucc 12) rfl
       have q243 := Oom.fuse_cancel _ _ _ _ _ _ q242 q228 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q244 := Oom.fuse_cancel _ _ _ _ _ _ q243 q227 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
       have q249 := fun (q226 : Oom.Miss true q232 → False) (q233 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q227 (Oom.dot (Int.ofNat 1) q228 (Oom.dot (Int.negSucc 12) q209 (Oom.dot (Int.ofNat 1) (Oom.L n)
         (Oom.dot (Int.ofNat 1) q229 (Oom.dot (Int.ofNat 1) q230 (Oom.dot (Int.negSucc 3) q45 q48)))))))) → False) (q234 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 12) q209 q194))) => have q247 := (fun
         (q236 : Oom.Holds true q232) => have q246 := (Oom.fuse_pos _ _ _ _ _ _ q245 rfl rfl rfl false _ q234 q236 :); (q233 q246 :) :); (Oom.pivot _ _ (fun (q235 : Oom.Miss true q232) => q226 q235) q247 :)
       let q251 := Oom.L (Nat.clog 2 (Nat.card v.Secret))
       let q252 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q251 (Oom.dot (Int.ofNat 1) q227 Oom.dotZ))
       have q257 := Oom.fuse_left _ _ _ _ _ _ q25 q45 (Int.ofNat 4) (Int.ofNat 4) rfl
       have q258 := Oom.fuse_left _ _ _ _ _ _ q257 q230 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q259 := Oom.fuse_left _ _ _ _ _ _ q258 q229 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q260 := Oom.fuse_left _ _ _ _ _ _ q259 q228 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q261 := Oom.fuse_right _ _ _ _ _ _ q260 q227 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q262 := Oom.fuse_cancel _ _ _ _ _ _ q261 q251 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q263 := Oom.fuse_both _ _ _ _ _ _ q262 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q267 := fun (q250 : Oom.Miss false q252 → False) (q253 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q251 q231)) → False) (q254 : Oom.Miss true q232) => have q265 := (fun (q256 : Oom.Holds false q252) =>
         have q264 := (Oom.fuse_pos _ _ _ _ _ _ q263 rfl rfl rfl true _ q254 q256 :); (q253 q264 :) :); (Oom.pivot _ _ (fun (q255 : Oom.Miss false q252) => q250 q255) q265 :)
       have q268 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (@Tape.card c v.Secret v.tape))
       have q269 := Oom.fuse_right _ _ _ _ _ _ q19 q227 (Int.ofNat 1) (Int.negSucc 0) rfl
       let q270 := Oom.L (Nat.clog 2 (2 ^ Tape.fee v.tape))
       have q271 := Oom.fuse_left _ _ _ _ _ _ q269 q270 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q272 := Oom.fuse_cancel _ _ _ _ _ _ q271 q251 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q273 := Oom.fuse_both _ _ _ _ _ _ q272 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q274 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q270 (Oom.dot (Int.ofNat 1) q227 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.C.two _)))
       have q275 := Oom.fuse_cancel _ _ _ _ _ _ q25 q227 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q276 := Oom.fuse_cancel _ _ _ _ _ _ q275 q270 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q277 := Oom.fuse_both _ _ _ _ _ _ q276 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q278 := Oom.fuse_pos _ _ _ _ _ _ q277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q274
       have q279 := Oom.fuse_neg _ _ _ _ _ _ q273 rfl rfl rfl false false q278
       have q280 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q251 (Oom.dot (Int.ofNat 1) q270 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q268) q279
       have q284 := Oom.fuse_right _ _ _ _ _ _ q19 q45 (Int.ofNat 4) (Int.negSucc 3) rfl
       have q285 := Oom.fuse_right _ _ _ _ _ _ q284 q230 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q286 := Oom.fuse_right _ _ _ _ _ _ q285 q229 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q287 := Oom.fuse_right _ _ _ _ _ _ q286 q228 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q288 := Oom.fuse_left _ _ _ _ _ _ q287 (Oom.L c.E) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q289 := Oom.fuse_cancel _ _ _ _ _ _ q288 q251 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q290 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q291 := Oom.fuse_cancel _ _ _ _ _ _ q25 q45 (Int.negSucc 3) (Int.ofNat 4) rfl
       have q292 := Oom.fuse_cancel _ _ _ _ _ _ q291 q230 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q293 := Oom.fuse_cancel _ _ _ _ _ _ q292 q229 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q294 := Oom.fuse_cancel _ _ _ _ _ _ q293 q228 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q295 := Oom.fuse_cancel _ _ _ _ _ _ q294 (Oom.L c.E) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       let q298 := Oom.L (c.T * c.P)
       have q300 := fun (q297 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.E) (Oom.dot (Int.negSucc 0) q298 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.E_eq c)))
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q298 _ _ _ rfl) q297)
       have q301 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (c.T * c.P))
       let q302 := Oom.L c.P
       have q303 := Oom.fuse_left _ _ _ _ _ _ q287 q302 (Int.negSucc 0) (Int.negSucc 0) rfl
       let q304 := Oom.L c.T
       have q305 := Oom.fuse_left _ _ _ _ _ _ q303 q304 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 q298 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q307 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q308 := Oom.fuse_left _ _ _ _ _ _ q25 q45 (Int.negSucc 3) (Int.negSucc 3) rfl
       have q309 := Oom.fuse_cancel _ _ _ _ _ _ q308 q230 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q310 := Oom.fuse_left _ _ _ _ _ _ q309 q229 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q311 := Oom.fuse_left _ _ _ _ _ _ q310 q228 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q312 := Oom.fuse_left _ _ _ _ _ _ q311 q302 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q313 := Oom.fuse_cancel _ _ _ _ _ _ q312 q304 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q314 := Oom.fuse_both _ _ _ _ _ _ q313 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q315 := Oom.fuse_cancel _ _ _ _ _ _ q291 q229 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q316 := Oom.fuse_cancel _ _ _ _ _ _ q315 q228 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 q302 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       let q320 := 2 ^ c.h
       let q321 := q320 * c.h
       let q322 := Oom.L (q321 / c.s ^ 4)
       let q323 := Oom.dot (Int.negSucc 0) q322 Oom.dotZ
       have q325 := fun (q319 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q302 q323))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@Scale.P_eq c))) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q322 q302 _ q323 rfl) q319)
       have q326 := Oom.fuse_right _ _ _ _ _ _ q284 q229 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q327 := Oom.fuse_right _ _ _ _ _ _ q326 q228 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q328 := Oom.fuse_left _ _ _ _ _ _ q327 q322 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q329 := Oom.fuse_cancel _ _ _ _ _ _ q328 q302 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q330 := Oom.fuse_both _ _ _ _ _ _ q329 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       let q332 := Oom.L (c.s ^ 4)
       let q333 := Oom.L q321
       let q334 := Oom.dot (Int.negSucc 0) q333 Oom.dotZ
       let q336 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q332 Oom.dotZ)
       have q337 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
       have q338 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q337)
       have q339 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q338)
       have q340 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q337)
       have q342 := fun (q331 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q322 (Oom.dot (Int.ofNat 1) q332 q334)))) (q335 : Oom.Miss false q336) => Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul
         (Binary.pow c.h q337) q339) (Binary.pow 4 q340) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q322 _ _ _ (@Oom.Order.step _ _ q333 q332 _ q334 rfl) rfl) q331) q335
       have q343 := Oom.fuse_left _ _ _ _ _ _ q327 q333 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q344 := Oom.fuse_left _ _ _ _ _ _ q343 q332 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q345 := Oom.fuse_cancel _ _ _ _ _ _ q344 q322 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q346 := Oom.fuse_both _ _ _ _ _ _ q345 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q347 := Oom.fuse_left _ _ _ _ _ _ q291 q229 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q348 := Oom.fuse_left _ _ _ _ _ _ q347 q228 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q349 := Oom.fuse_left _ _ _ _ _ _ q348 q333 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q350 := Oom.fuse_cancel _ _ _ _ _ _ q349 q332 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q351 := Oom.fuse_both _ _ _ _ _ _ q350 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q352 := Oom.fuse_cancel _ _ _ _ _ _ q25 q229 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q353 := Oom.fuse_cancel _ _ _ _ _ _ q352 q228 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q354 := Oom.fuse_cancel _ _ _ _ _ _ q353 q333 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q355 := Oom.fuse_both _ _ _ _ _ _ q354 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       let q357 := Oom.L q320
       let q358 := Oom.dot (Int.negSucc 0) q357 Oom.dotZ
       have q362 := fun (q356 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q333 (Oom.dot (Int.negSucc 0) q228 q358)))) (q359 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q358)) (q360 : Oom.Miss false
         (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q228 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q333 _ _ _ (@Oom.Order.step _ _ q357 q228 _ q358 rfl) rfl) q356) q359 q360
       have q363 := Oom.fuse_right _ _ _ _ _ _ q19 q229 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q364 := Oom.fuse_left _ _ _ _ _ _ q363 q357 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q365 := Oom.fuse_cancel _ _ _ _ _ _ q364 q228 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q366 := Oom.fuse_cancel _ _ _ _ _ _ q365 q333 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q368 := Oom.fuse_neg _ _ _ _ _ _ q367 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q352 q357 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
         (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powTwo_lo _ q320 rfl)))
       have q369 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
       let q370 := Oom.V c.dJ
       have q371 := Oom.fuse_right _ _ _ _ _ _ q369 q370 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
       have q372 := Oom.fuse_cancel _ _ _ _ _ _ q371 q230 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
       have q373 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q374 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
       have q375 := Oom.fuse_right _ _ _ _ _ _ q374 q147 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
       have q376 := Oom.fuse_cancel _ _ _ _ _ _ q375 q370 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q377 := Oom.fuse_both _ _ _ _ _ _ q376 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q378 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
       have q379 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
       have q380 := Oom.fuse_right _ _ _ _ _ _ q378 q45 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q379
       have q381 := Oom.fuse_cancel _ _ _ _ _ _ q380 q147 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q383 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
       have q384 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       have q385 := Oom.fuse_right _ _ _ _ _ _ q383 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q384
       have q386 := Oom.fuse_cancel _ _ _ _ _ _ q385 q45 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q388 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q18 q29)
       have q389 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
         (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q390 := Oom.fuse_cancel _ _ _ _ _ _ q389 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
         (Int.ofNat 0))
       have q391 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q392 := Oom.fuse_both _ _ _ _ _ _ q390 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q391
       have q393 := Oom.fuse_pos _ _ _ _ _ _ q392 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q388
       have q394 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q64 q145)
       have q395 := Oom.fuse_pos _ _ _ _ _ _ q387 rfl rfl rfl false _ q393 q394
       have q396 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q165 q175)
       have q397 := Oom.fuse_pos _ _ _ _ _ _ q382 rfl rfl rfl false _ q395 q396
       let q399 := Oom.V (shield 1000000000000000000 * c.dp)
       have q401 := fun (q398 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q370 (Oom.dot (Int.negSucc 0) q399 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q399 q370 _ _ rfl) q398)
       have q402 := Oom.fuse_right _ _ _ _ _ _ q19 q147 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
       have q403 := Oom.fuse_left _ _ _ _ _ _ q402 q399 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q404 := Oom.fuse_cancel _ _ _ _ _ _ q403 q370 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q405 := Oom.fuse_both _ _ _ _ _ _ q404 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q406 := Oom.fuse_cancel _ _ _ _ _ _ q25 q147 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
       have q407 := Oom.fuse_cancel _ _ _ _ _ _ q406 q399 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q408 := Oom.fuse_both _ _ _ _ _ _ q407 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q409 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q399 (Oom.dot (Int.negSucc 999999999999999999) q147 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (shield_eq 1000000000000000000))
       have q410 := Oom.fuse_pos _ _ _ _ _ _ q408 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q409
       have q411 := Oom.fuse_neg _ _ _ _ _ _ q405 rfl rfl rfl false false q410
       have q412 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q401 q411)
       have q413 := Oom.fuse_pos _ _ _ _ _ _ q377 rfl rfl rfl false _ q397 q412
       let q415 := Oom.V (shield 1000000000000000000 * c.dJ)
       have q417 := fun (q414 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q230 (Oom.dot (Int.negSucc 0) q415 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q415 q230 _ _ rfl) q414)
       have q418 := Oom.fuse_right _ _ _ _ _ _ q19 q370 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
       have q419 := Oom.fuse_left _ _ _ _ _ _ q418 q415 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q420 := Oom.fuse_cancel _ _ _ _ _ _ q419 q230 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q421 := Oom.fuse_both _ _ _ _ _ _ q420 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q422 := Oom.fuse_cancel _ _ _ _ _ _ q25 q370 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
       have q423 := Oom.fuse_cancel _ _ _ _ _ _ q422 q415 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q424 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q425 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q415 (Oom.dot (Int.negSucc 999999999999999999) q370 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (shield_eq 1000000000000000000))
       have q426 := Oom.fuse_pos _ _ _ _ _ _ q424 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q425
       have q427 := Oom.fuse_neg _ _ _ _ _ _ q421 rfl rfl rfl false false q426
       have q428 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q417 q427)
       have q429 := Oom.fuse_pos _ _ _ _ _ _ q373 rfl rfl rfl false _ q413 q428
       let q431 := Oom.V (shield 1000000000000000000 * c.dT)
       have q433 := fun (q430 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q229 (Oom.dot (Int.negSucc 0) q431 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.h_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q431 q229 _ _ rfl) q430)
       have q434 := Oom.fuse_right _ _ _ _ _ _ q19 q230 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
       have q435 := Oom.fuse_left _ _ _ _ _ _ q434 q431 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q436 := Oom.fuse_cancel _ _ _ _ _ _ q435 q229 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q437 := Oom.fuse_both _ _ _ _ _ _ q436 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q438 := Oom.fuse_cancel _ _ _ _ _ _ q25 q230 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
       have q439 := Oom.fuse_cancel _ _ _ _ _ _ q438 q431 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q440 := Oom.fuse_both _ _ _ _ _ _ q439 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q441 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q431 (Oom.dot (Int.negSucc 999999999999999999) q230 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
         (shield_eq 1000000000000000000))
       have q442 := Oom.fuse_pos _ _ _ _ _ _ q440 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q441
       have q443 := Oom.fuse_neg _ _ _ _ _ _ q437 rfl rfl rfl false false q442
       have q444 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q433 q443)
       have q445 := Oom.fuse_right _ _ _ _ _ _ q25 q230 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
       have q446 := Oom.fuse_cancel _ _ _ _ _ _ q445 q229 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q447 := Oom.fuse_both _ _ _ _ _ _ q446 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q448 := Oom.fuse_pos _ _ _ _ _ _ q447 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q429 q444
       have q449 := Oom.fuse_right _ _ _ _ _ _ q25 q229 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q450 := Oom.fuse_cancel _ _ _ _ _ _ q449 q357 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q451 := Oom.fuse_both _ _ _ _ _ _ q450 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q452 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q357 (Oom.dot (Int.negSucc 0) q229 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q320))
       have q453 := Oom.fuse_pos _ _ _ _ _ _ q451 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q448 q452
       let q454 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q333 (Oom.dot (Int.negSucc 0) q228 (Oom.dot (Int.negSucc 0) q229 Oom.dotZ)))
       have q455 := Oom.FM.Forward.constImp (Oom.Miss false q454) _ q453
       have q456 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
       have q457 := Oom.fuse_right _ _ _ _ _ _ q456 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 199999999999999999999999999999999999999999999999999999) rfl
       have q458 := Oom.fuse_cancel _ _ _ _ _ _ q457 q228 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q459 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 59))
       have q460 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 200000000000000000000000000000000000000000000000000000) (Int.ofNat 200000000000000000000000000000000000000000000000000000000000000000000003)
       have q461 := Oom.fuse_cancel _ _ _ _ _ _ q460 q3 (Int.negSucc 199999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q462 := @Eq.refl ℤ (Int.negSucc 200000000000000000000000000000000000000000000000000000000000000000000002)
       have q463 := Oom.fuse_both _ _ _ _ _ _ q461 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q462
       have q464 := Oom.fuse_pos _ _ _ _ _ _ q463 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q388
       let q466 := Oom.L (shield 1000000000000000000 * c.dT)
       have q468 := fun (q465 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q228 (Oom.dot (Int.negSucc 0) q466 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.h_lower c) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q466 q228 _ _ rfl) q465)
       have q469 := Oom.fuse_right _ _ _ _ _ _ q19 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.ofNat 4000000000000000000000000000000000000000000000000000000) rfl
       have q470 := Oom.fuse_left _ _ _ _ _ _ q469 q466 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q471 := Oom.fuse_cancel _ _ _ _ _ _ q470 q228 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q472 := Oom.fuse_both _ _ _ _ _ _ q471 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
       let q474 := Oom.L c.dT
       have q478 := fun (q473 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q466 (Oom.dot (Int.negSucc 0) q474 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))))) (q475 : Oom.Miss false
         (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (q476 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q474 Oom.dotZ))) =>
         Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q466 _ _ _ (@Oom.Order.step _ _ _ q474 _ _ rfl) rfl) q473) q475 q476
       have q479 := Oom.fuse_left _ _ _ _ _ _ q469 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q480 := Oom.fuse_left _ _ _ _ _ _ q479 q474 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q481 := Oom.fuse_cancel _ _ _ _ _ _ q480 q466 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q482 := Oom.fuse_both _ _ _ _ _ _ q481 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
       have q483 := Oom.fuse_cancel _ _ _ _ _ _ q25 q3 (Int.ofNat 4000000000000000000000000000000000000000000000000000000) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) rfl
       have q484 := Oom.fuse_left _ _ _ _ _ _ q483 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q485 := Oom.fuse_cancel _ _ _ _ _ _ q484 q474 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q486 := Oom.fuse_both _ _ _ _ _ _ q485 Oom.dotU (Int.ofNat 59) (Int.ofNat 0) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
       let q488 := Oom.L (c.S ^ 4)
       have q490 := fun (q487 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q474 (Oom.dot (Int.negSucc 0) q488 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.dT_eq c)))
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q488 q474 _ _ rfl) q487)
       have q491 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.S ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
       have q492 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
       have q493 := Oom.fuse_right _ _ _ _ _ _ q492 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
       have q494 := Oom.fuse_left _ _ _ _ _ _ q493 (Oom.L c.S) (Int.negSucc 3) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 3))
       have q495 := Oom.fuse_cancel _ _ _ _ _ _ q494 q488 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q496 := Oom.fuse_both _ _ _ _ _ _ q495 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       let q498 := Oom.L (2 ^ c.dS)
       have q500 := fun (q497 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.S) (Oom.dot (Int.negSucc 0) q498 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.S_eq c)))
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q498 _ _ _ rfl) q497)
       have q501 := Oom.fuse_left _ _ _ _ _ _ q79 q71 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q502 := Oom.fuse_cancel _ _ _ _ _ _ q501 q498 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q503 := Oom.fuse_both _ _ _ _ _ _ q502 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q504 := Oom.fuse_neg _ _ _ _ _ _ q503 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q138
       have q505 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q498 (Oom.dot (Int.negSucc 0) q71 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dS))) q504
       have q506 := Oom.fuse_cancel _ _ _ _ _ _ q130 q498 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q507 := Oom.fuse_both _ _ _ _ _ _ q506 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q508 := Oom.fuse_pos _ _ _ _ _ _ q507 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q505)
       have q509 := Oom.fuse_left _ _ _ _ _ _ q79 q498 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q510 := Oom.fuse_cancel _ _ _ _ _ _ q509 (Oom.L c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q511 := Oom.fuse_both _ _ _ _ _ _ q510 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q512 := Oom.fuse_neg _ _ _ _ _ _ q511 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q508
       have q513 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q500 q512)
       have q514 := Oom.fuse_cancel _ _ _ _ _ _ q130 (Oom.L c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q515 := Oom.fuse_both _ _ _ _ _ _ q514 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q516 := Oom.fuse_pos _ _ _ _ _ _ q515 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q513
       have q517 := Oom.fuse_neg _ _ _ _ _ _ q496 rfl rfl rfl false false q516
       have q518 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q488 (Oom.dot (Int.negSucc 3) (Oom.L c.S) Oom.dotZ)))) _ q491 q517
       have q519 := Oom.fuse_cancel _ _ _ _ _ _ q483 q488 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q520 := Oom.fuse_both _ _ _ _ _ _ q519 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q521 := Oom.fuse_pos _ _ _ _ _ _ q520 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q518)
       have q522 := Oom.fuse_left _ _ _ _ _ _ q469 q488 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q523 := Oom.fuse_cancel _ _ _ _ _ _ q522 q474 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q524 := Oom.fuse_both _ _ _ _ _ _ q523 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q525 := Oom.fuse_neg _ _ _ _ _ _ q524 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q521
       have q526 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q490 q525)
       have q527 := Oom.fuse_pos _ _ _ _ _ _ q486 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q25 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
         (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1000000000000000000 (shield_eq 1000000000000000000) 59 (@Eq.refl Bool true)))) q526
       have q528 := Oom.fuse_neg _ _ _ _ _ _ q482 rfl rfl rfl false false q527
       have q529 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
       have q530 := Oom.fuse_cancel _ _ _ _ _ _ q529 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q531 := Oom.fuse_both _ _ _ _ _ _ q530 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
       have q532 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
       have q533 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q532
       have q534 := Oom.fuse_pos _ _ _ _ _ _ q531 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q533
       let q535 := Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) q466 (Oom.dot (Int.negSucc 3999999999999999999999999999999999999999999999999999999) q3 Oom.dotZ))
       have q536 := Oom.FM.Forward.constImp (Oom.Miss false q535) _ q534
       have q537 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000001)
       have q538 := Oom.fuse_cancel _ _ _ _ _ _ q537 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q539 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000)
       have q540 := Oom.fuse_both _ _ _ _ _ _ q538 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q539
       have q541 := Oom.fuse_pos _ _ _ _ _ _ q540 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q388
       have q542 := Oom.fuse_right _ _ _ _ _ _ q25 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) rfl
       have q543 := Oom.fuse_cancel _ _ _ _ _ _ q542 q474 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q544 := Oom.fuse_both _ _ _ _ _ _ q543 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q545 := Oom.fuse_pos _ _ _ _ _ _ q544 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q541 q526
       have q546 := Oom.FM.Forward.constImp (Oom.Miss false q535) _ q545
       have q547 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q478 q528 q536 q546)
       have q548 := Oom.fuse_cancel _ _ _ _ _ _ q483 q466 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q549 := Oom.fuse_both _ _ _ _ _ _ q548 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q550 := Oom.fuse_pos _ _ _ _ _ _ q549 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q547
       have q551 := Oom.fuse_neg _ _ _ _ _ _ q472 rfl rfl rfl false false q550
       have q552 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q468 q551)
       have q553 := Oom.fuse_pos _ _ _ _ _ _ q459 rfl rfl rfl false _ q464 q552
       have q554 := Oom.FM.Forward.constImp (Oom.Miss false q454) _ q553
       have q555 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q362 q368 q455 q554)
       have q556 := Oom.fuse_pos _ _ _ _ _ _ q355 rfl rfl rfl true _ Oom.miss_zero q555
       have q557 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
       have q558 := Oom.fuse_right _ _ _ _ _ _ q492 q45 (Int.ofNat 4) (Int.negSucc 0) rfl
       let q559 := Oom.L c.s
       have q560 := Oom.fuse_left _ _ _ _ _ _ q558 q559 (Int.ofNat 4) (Int.ofNat 1) rfl
       have q561 := Oom.fuse_cancel _ _ _ _ _ _ q560 q332 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q562 := Oom.fuse_both _ _ _ _ _ _ q561 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q563 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
       have q564 := Oom.fuse_right _ _ _ _ _ _ q19 q45 (Int.ofNat 1) (Int.negSucc 0) rfl
       let q565 := Oom.L (2 ^ c.S)
       have q566 := Oom.fuse_left _ _ _ _ _ _ q564 q565 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q567 := Oom.fuse_cancel _ _ _ _ _ _ q566 q559 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q568 := Oom.fuse_both _ _ _ _ _ _ q567 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q569 := Oom.fuse_cancel _ _ _ _ _ _ q25 q45 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q570 := Oom.fuse_cancel _ _ _ _ _ _ q569 q565 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q571 := Oom.fuse_both _ _ _ _ _ _ q570 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q572 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q565 (Oom.dot (Int.ofNat 1) q45 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S)))
       have q573 := Oom.fuse_pos _ _ _ _ _ _ q571 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q572
       have q574 := Oom.fuse_neg _ _ _ _ _ _ q568 rfl rfl rfl false false q573
       have q575 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q559 (Oom.dot (Int.ofNat 1) q565 Oom.dotZ)))) _ q563 q574
       have q576 := Oom.fuse_cancel _ _ _ _ _ _ q569 q559 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q577 := Oom.fuse_both _ _ _ _ _ _ q576 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q578 := Oom.fuse_pos _ _ _ _ _ _ q577 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q575)
       have q579 := Oom.fuse_neg _ _ _ _ _ _ q562 rfl rfl rfl false false q578
       have q580 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
       have q581 := Oom.fuse_right _ _ _ _ _ _ q580 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) rfl
       have q582 := Oom.fuse_cancel _ _ _ _ _ _ q581 q45 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q583 := Oom.fuse_both _ _ _ _ _ _ q582 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q584 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q585 := Oom.fuse_cancel _ _ _ _ _ _ q584 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q586 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q587 := Oom.fuse_both _ _ _ _ _ _ q585 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q586
       have q588 := Oom.fuse_pos _ _ _ _ _ _ q587 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q388
       have q589 := Oom.fuse_pos _ _ _ _ _ _ q583 rfl rfl rfl true _ q588 q394
       have q590 := Oom.fuse_cancel _ _ _ _ _ _ q284 q332 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q591 := Oom.fuse_both _ _ _ _ _ _ q590 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q592 := Oom.fuse_neg _ _ _ _ _ _ q591 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q589
       have q593 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q332 (Oom.dot (Int.ofNat 4) q559 Oom.dotZ)))) (Oom.Miss false q336) _ q557 q579 q592
       have q594 := Oom.fuse_pos _ _ _ _ _ _ q351 rfl rfl rfl true _ q556 (Oom.FM.Forward.toHolds _ _ q593)
       have q595 := Oom.fuse_neg _ _ _ _ _ _ q346 rfl rfl rfl false false q594
       have q596 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
       have q597 := Oom.fuse_right _ _ _ _ _ _ q492 q45 (Int.negSucc 3) (Int.ofNat 1) rfl
       have q598 := Oom.fuse_left _ _ _ _ _ _ q597 q559 (Int.negSucc 3) (Int.negSucc 0) rfl
       have q599 := Oom.fuse_cancel _ _ _ _ _ _ q598 q332 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q600 := Oom.fuse_both _ _ _ _ _ _ q599 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q603 := fun (q601 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q559 (Oom.dot (Int.negSucc 0) q565 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c)))
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q565 q559 _ _ rfl) q601)
       have q604 := Oom.fuse_right _ _ _ _ _ _ q19 q45 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q605 := Oom.fuse_left _ _ _ _ _ _ q604 q565 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q606 := Oom.fuse_cancel _ _ _ _ _ _ q605 q559 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q607 := Oom.fuse_both _ _ _ _ _ _ q606 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q608 := Oom.fuse_cancel _ _ _ _ _ _ q25 q45 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q609 := Oom.fuse_cancel _ _ _ _ _ _ q608 q565 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q610 := Oom.fuse_both _ _ _ _ _ _ q609 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q611 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q565 (Oom.dot (Int.negSucc 0) q45 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S)))
       have q612 := Oom.fuse_pos _ _ _ _ _ _ q610 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q611
       have q613 := Oom.fuse_neg _ _ _ _ _ _ q607 rfl rfl rfl false false q612
       have q614 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q603 q613)
       have q615 := Oom.fuse_cancel _ _ _ _ _ _ q608 q559 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q616 := Oom.fuse_both _ _ _ _ _ _ q615 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q617 := Oom.fuse_pos _ _ _ _ _ _ q616 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q614
       have q618 := Oom.fuse_neg _ _ _ _ _ _ q600 rfl rfl rfl false false q617
       have q619 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q332 (Oom.dot (Int.negSucc 3) q559 Oom.dotZ)))) _ q596 q618
       have q620 := Oom.fuse_right _ _ _ _ _ _ q25 q45 (Int.negSucc 3) (Int.negSucc 3) rfl
       have q621 := Oom.fuse_cancel _ _ _ _ _ _ q620 q332 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q622 := Oom.fuse_both _ _ _ _ _ _ q621 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q623 := Oom.fuse_pos _ _ _ _ _ _ q587 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q388
       have q624 := Oom.fuse_pos _ _ _ _ _ _ q583 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q623 q394
       have q625 := Oom.fuse_pos _ _ _ _ _ _ q622 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q624 (Oom.FM.Forward.toHolds _ _ q619)
       have q626 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q322 (Oom.dot (Int.negSucc 0) q228 (Oom.dot (Int.negSucc 0) q229 (Oom.dot (Int.ofNat 4) q45 Oom.dotZ)))))) _ q625
       have q627 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q342 q595 q626)
       have q628 := Oom.fuse_cancel _ _ _ _ _ _ q316 q322 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q629 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q630 := Oom.fuse_pos _ _ _ _ _ _ q629 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q627
       have q631 := Oom.fuse_neg _ _ _ _ _ _ q330 rfl rfl rfl false false q630
       have q632 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q325 q631)
       have q633 := Oom.fuse_pos _ _ _ _ _ _ q318 rfl rfl rfl true _ Oom.miss_zero q632
       let q635 := Oom.L (2 ^ c.dT)
       have q637 := fun (q634 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q304 (Oom.dot (Int.negSucc 0) q635 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.T_eq c)))
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q635 q304 _ _ rfl) q634)
       have q638 := Oom.fuse_right _ _ _ _ _ _ q19 q230 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q639 := Oom.fuse_left _ _ _ _ _ _ q638 q635 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q640 := Oom.fuse_cancel _ _ _ _ _ _ q639 q304 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q641 := Oom.fuse_both _ _ _ _ _ _ q640 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q642 := Oom.fuse_cancel _ _ _ _ _ _ q25 q230 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q643 := Oom.fuse_cancel _ _ _ _ _ _ q642 q635 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q644 := Oom.fuse_both _ _ _ _ _ _ q643 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q645 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q635 (Oom.dot (Int.negSucc 0) q230 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT)))
       have q646 := Oom.fuse_pos _ _ _ _ _ _ q644 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q645
       have q647 := Oom.fuse_neg _ _ _ _ _ _ q641 rfl rfl rfl false false q646
       have q648 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q637 q647)
       have q649 := Oom.fuse_pos _ _ _ _ _ _ q314 rfl rfl rfl true _ q633 q648
       have q650 := Oom.fuse_neg _ _ _ _ _ _ q307 rfl rfl rfl false false q649
       have q651 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
         (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q652 := Oom.fuse_cancel _ _ _ _ _ _ q651 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q653 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q654 := Oom.fuse_both _ _ _ _ _ _ q652 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q653
       have q655 := Oom.fuse_pos _ _ _ _ _ _ q654 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q388
       have q656 := Oom.fuse_right _ _ _ _ _ _ q378 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
       have q657 := Oom.fuse_cancel _ _ _ _ _ _ q656 q45 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q658 := Oom.fuse_both _ _ _ _ _ _ q657 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q659 := Oom.fuse_pos _ _ _ _ _ _ q658 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q655 q394
       have q660 := Oom.fuse_right _ _ _ _ _ _ q374 q45 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
       have q661 := Oom.fuse_cancel _ _ _ _ _ _ q660 q147 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q662 := Oom.fuse_both _ _ _ _ _ _ q661 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q663 := Oom.fuse_pos _ _ _ _ _ _ q662 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q659 q396
       have q664 := Oom.fuse_right _ _ _ _ _ _ q369 q147 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
       have q665 := Oom.fuse_cancel _ _ _ _ _ _ q664 q370 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
       have q666 := Oom.fuse_both _ _ _ _ _ _ q665 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q667 := Oom.fuse_pos _ _ _ _ _ _ q666 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q663 q412
       have q668 := Oom.fuse_right _ _ _ _ _ _ q25 q370 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
       have q669 := Oom.fuse_cancel _ _ _ _ _ _ q668 q230 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q670 := Oom.fuse_both _ _ _ _ _ _ q669 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q671 := Oom.fuse_pos _ _ _ _ _ _ q670 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q667 q428
       have q672 := Oom.fuse_right _ _ _ _ _ _ q25 q230 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q673 := Oom.fuse_cancel _ _ _ _ _ _ q672 q304 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q674 := Oom.fuse_both _ _ _ _ _ _ q673 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q675 := Oom.fuse_pos _ _ _ _ _ _ q674 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q671 q648
       let q676 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q298 q231)
       have q677 := Oom.FM.Forward.constImp (Oom.Miss false q676) _ q675
       have q678 := Oom.fuse_right _ _ _ _ _ _ q25 q45 (Int.ofNat 4) (Int.ofNat 4) rfl
       have q679 := Oom.fuse_right _ _ _ _ _ _ q678 q229 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q680 := Oom.fuse_right _ _ _ _ _ _ q679 q228 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q681 := Oom.fuse_cancel _ _ _ _ _ _ q680 q302 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q682 := Oom.fuse_both _ _ _ _ _ _ q681 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q683 := Oom.fuse_left _ _ _ _ _ _ q542 q45 (Int.ofNat 4) (Int.ofNat 4) rfl
       have q684 := Oom.fuse_left _ _ _ _ _ _ q683 q229 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q685 := Oom.fuse_cancel _ _ _ _ _ _ q684 q228 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q686 := Oom.fuse_both _ _ _ _ _ _ q685 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) (@Eq.refl ℤ (Int.negSucc 59))
       have q687 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 4)
       have q688 := Oom.fuse_left _ _ _ _ _ _ q687 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
       have q689 := Oom.fuse_left _ _ _ _ _ _ q688 q45 (Int.ofNat 4) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 4))
       have q690 := Oom.fuse_right _ _ _ _ _ _ q689 q230 (Int.negSucc 999999999999999999) (Int.negSucc 249999999999999999) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
       have q691 := Oom.fuse_cancel _ _ _ _ _ _ q690 q229 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q692 := Oom.fuse_both _ _ _ _ _ _ q691 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 14) rfl
       have q693 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000) (Int.ofNat 1)
       have q694 := Oom.fuse_left _ _ _ _ _ _ q693 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
       have q695 := Oom.fuse_left _ _ _ _ _ _ q694 q45 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q696 := @Eq.refl ℤ (Int.negSucc 249999999999999999999999999999999999)
       have q697 := Oom.fuse_right _ _ _ _ _ _ q695 q370 (Int.negSucc 999999999999999999) (Int.negSucc 249999999999999999999999999999999999) q696
       have q698 := Oom.fuse_cancel _ _ _ _ _ _ q697 q230 (Int.negSucc 249999999999999999) (Int.ofNat 1) rfl
       have q699 := Oom.fuse_both _ _ _ _ _ _ q698 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 14) rfl
       have q700 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000000000000000000000) (Int.ofNat 1)
       have q701 := Oom.fuse_left _ _ _ _ _ _ q700 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
       have q702 := Oom.fuse_left _ _ _ _ _ _ q701 q45 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q703 := @Eq.refl ℤ (Int.negSucc 249999999999999999999999999999999999999999999999999999)
       have q704 := Oom.fuse_right _ _ _ _ _ _ q702 q147 (Int.negSucc 999999999999999999) (Int.negSucc 249999999999999999999999999999999999999999999999999999) q703
       have q705 := Oom.fuse_cancel _ _ _ _ _ _ q704 q370 (Int.negSucc 249999999999999999999999999999999999) (Int.ofNat 1) rfl
       have q706 := Oom.fuse_both _ _ _ _ _ _ q705 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 14) rfl
       have q707 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 250000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
       have q708 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999)
       have q709 := Oom.fuse_left _ _ _ _ _ _ q707 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) q708
       have q710 := @Eq.refl ℤ (Int.negSucc 249999999999999999999999999999999999999999999999999999999999999999999998)
       have q711 := Oom.fuse_both _ _ _ _ _ _ q709 q45 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 249999999999999999999999999999999999999999999999999999999999999999999998) q710
       have q712 := Oom.fuse_cancel _ _ _ _ _ _ q711 q147 (Int.negSucc 249999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q713 := Oom.fuse_both _ _ _ _ _ _ q712 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 14) rfl
       have q714 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 249999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 5)
       have q715 := @Eq.refl ℤ (Int.negSucc 249999999999999999999999999999999999999999999999999999999999999999999999000000000000000000999999999999999999999999999999999999999999999999999999)
       have q716 := Oom.fuse_both _ _ _ _ _ _ q714 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.negSucc 49999999999999999999999999999999999999999999999999999999999999999999999800000000000000000199999999999999999999999999999999999999999999999999999) q715
       have q717 := Oom.fuse_cancel _ _ _ _ _ _ q716 q45 (Int.negSucc 249999999999999999999999999999999999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q718 := Oom.fuse_both _ _ _ _ _ _ q717 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 14))
       have q719 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 49999999999999999999999999999999999999999999999999999999999999999999999800000000000000000200000000000000000000000000000000000000000000000000000)
         (Int.ofNat 49999999999999999999999999999999999999999999999999999999999999999999999800000000000000000200000000000000000000000000000000000000000000000000000000000000000000003)
       have q720 := Oom.fuse_cancel _ _ _ _ _ _ q719 q3 (Int.negSucc 49999999999999999999999999999999999999999999999999999999999999999999999800000000000000000199999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
         (Int.ofNat 0))
       have q721 := @Eq.refl ℤ (Int.negSucc 49999999999999999999999999999999999999999999999999999999999999999999999800000000000000000200000000000000000000000000000000000000000000000000000000000000000000002)
       have q722 := Oom.fuse_both _ _ _ _ _ _ q720 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q721
       have q723 := Oom.fuse_pos _ _ _ _ _ _ q722 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q388
       have q724 := Oom.fuse_pos _ _ _ _ _ _ q718 rfl rfl rfl false _ q723 q394
       have q725 := Oom.fuse_pos _ _ _ _ _ _ q713 rfl rfl rfl false _ q724 q396
       have q726 := Oom.fuse_pos _ _ _ _ _ _ q706 rfl rfl rfl false _ q725 q412
       have q727 := Oom.fuse_pos _ _ _ _ _ _ q699 rfl rfl rfl false _ q726 q428
       have q728 := Oom.fuse_pos _ _ _ _ _ _ q692 rfl rfl rfl false _ q727 q444
       have q729 := Oom.fuse_pos _ _ _ _ _ _ q686 rfl rfl rfl false _ q728 q552
       have q730 := Oom.fuse_pos _ _ _ _ _ _ q682 rfl rfl rfl false _ q729 q632
       have q731 := Oom.FM.Forward.constImp (Oom.Miss false q676) _ q730
       have q732 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q298 (Oom.dot (Int.negSucc 0) q304 (Oom.dot (Int.negSucc 0) q302 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
         (Oom.dot (Int.negSucc 0) q304 Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q302 Oom.dotZ))) _ q301 q650 q677 q731
       have q733 := Oom.fuse_cancel _ _ _ _ _ _ q294 q298 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q734 := Oom.fuse_both _ _ _ _ _ _ q733 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q735 := Oom.fuse_pos _ _ _ _ _ _ q734 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q732)
       have q736 := Oom.fuse_left _ _ _ _ _ _ q287 q298 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q737 := Oom.fuse_cancel _ _ _ _ _ _ q736 (Oom.L c.E) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q738 := Oom.fuse_both _ _ _ _ _ _ q737 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q739 := Oom.fuse_neg _ _ _ _ _ _ q738 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q735
       have q740 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q300 q739)
       have q741 := Oom.fuse_pos _ _ _ _ _ _ q296 rfl rfl rfl true _ Oom.miss_zero q740
       have q742 := Oom.fuse_neg _ _ _ _ _ _ q290 rfl rfl rfl true true q741
       have q744 := Oom.fuse_right _ _ _ _ _ _ q19 q31 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q745 := Oom.fuse_right _ _ _ _ _ _ q744 q45 (Int.negSucc 3) (Int.ofNat 4) rfl
       have q746 := Oom.fuse_right _ _ _ _ _ _ q745 q230 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q747 := Oom.fuse_right _ _ _ _ _ _ q746 q229 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q748 := Oom.fuse_right _ _ _ _ _ _ q747 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q749 := Oom.fuse_right _ _ _ _ _ _ q748 q209 (Int.negSucc 12) (Int.ofNat 13) rfl
       have q750 := Oom.fuse_right _ _ _ _ _ _ q749 q228 (Int.ofNat 1) (Int.negSucc 0) rfl
       let q751 := 0 + n
       let q752 := floorAt c q751
       let q753 := Scale.pageCount c * q752
       let q754 := q753 * c.q
       let q755 := Oom.L q754
       have q756 := Oom.fuse_left _ _ _ _ _ _ q750 q755 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q757 := Oom.fuse_cancel _ _ _ _ _ _ q756 q227 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q758 := Oom.fuse_both _ _ _ _ _ _ q757 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q759 := Oom.fuse_cancel _ _ _ _ _ _ q25 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q760 := Oom.fuse_cancel _ _ _ _ _ _ q759 q45 (Int.ofNat 4) (Int.negSucc 3) rfl
       have q761 := Oom.fuse_cancel _ _ _ _ _ _ q760 q230 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q762 := Oom.fuse_cancel _ _ _ _ _ _ q761 q229 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q763 := Oom.fuse_cancel _ _ _ _ _ _ q762 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q764 := Oom.fuse_cancel _ _ _ _ _ _ q763 q209 (Int.ofNat 13) (Int.negSucc 12) rfl
       have q765 := Oom.fuse_cancel _ _ _ _ _ _ q764 q228 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q766 := Oom.fuse_cancel _ _ _ _ _ _ q765 q755 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q767 := Oom.fuse_both _ _ _ _ _ _ q766 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
       let q768 := Oom.L q753
       let q769 := Oom.L c.q
       have q770 := @And.left (Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q755 (Oom.dot 1 q768 (Oom.dot 1 q769 Oom.dotZ)))) → Oom.Miss false (Oom.dot (-1) Oom.dotU (Oom.dot (-1) q755 Oom.dotZ)) → False) ((Oom.Miss false (Oom.dot
         (-1) Oom.dotU (Oom.dot (-1) q755 Oom.dotZ)) → Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1 q768 Oom.dotZ)) → False) ∧ (Oom.Miss false (Oom.dot (-1) Oom.dotU (Oom.dot (-1) q755 Oom.dotZ)) → Oom.Miss false (Oom.dot 0 Oom.dotU
         (Oom.dot 1 q769 Oom.dotZ)) → False)) (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q754))
       have q771 := Oom.fuse_left _ _ _ _ _ _ q750 q769 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q772 := Oom.fuse_left _ _ _ _ _ _ q771 q768 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q773 := Oom.fuse_cancel _ _ _ _ _ _ q772 q755 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q774 := Oom.fuse_both _ _ _ _ _ _ q773 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q775 := Oom.fuse_right _ _ _ _ _ _ q760 q370 (Int.negSucc 9) (Int.negSucc 9) rfl
       have q776 := Oom.fuse_cancel _ _ _ _ _ _ q775 q230 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q777 := Oom.fuse_cancel _ _ _ _ _ _ q776 q229 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q778 := Oom.fuse_cancel _ _ _ _ _ _ q777 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q779 := Oom.fuse_both _ _ _ _ _ _ q778 q209 (Int.ofNat 13) (Int.ofNat 7) (Int.ofNat 20) rfl
       have q780 := Oom.fuse_cancel _ _ _ _ _ _ q779 q228 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q781 := Oom.fuse_left _ _ _ _ _ _ q780 q769 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q782 := Oom.fuse_cancel _ _ _ _ _ _ q781 q768 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q783 := Oom.fuse_both _ _ _ _ _ _ q782 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
       have q784 := Oom.fuse_cancel _ _ _ _ _ _ q25 q370 (Int.negSucc 9) (Int.ofNat 10) rfl
       have q785 := Oom.fuse_cancel _ _ _ _ _ _ q784 q209 (Int.ofNat 20) (Int.negSucc 19) rfl
       have q786 := Oom.fuse_cancel _ _ _ _ _ _ q785 q769 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q787 := Oom.fuse_both _ _ _ _ _ _ q786 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q788 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.q_eq c))
       have q789 := Oom.fuse_right _ _ _ _ _ _ q19 q370 (Int.ofNat 10) (Int.negSucc 9) rfl
       have q790 := Oom.fuse_right _ _ _ _ _ _ q789 q209 (Int.negSucc 19) (Int.ofNat 20) rfl
       let q791 := c.p ^ 20
       let q792 := Oom.L (c.H / q791)
       have q793 := Oom.fuse_left _ _ _ _ _ _ q790 q792 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q794 := Oom.fuse_cancel _ _ _ _ _ _ q793 q769 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q795 := Oom.fuse_both _ _ _ _ _ _ q794 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       let q797 := Oom.L q791
       let q798 := Oom.L c.H
       let q800 := Oom.dot (Int.negSucc 0) q792 Oom.dotZ
       have q801 := Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.H / q791))
       have q803 := fun (q796 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q792 (Oom.dot (Int.negSucc 0) q797 (Oom.dot (Int.ofNat 1) q798 Oom.dotZ))))) (q799 : Oom.Miss false (Oom.dot
         (Int.negSucc 0) Oom.dotU q800)) => And.left q801 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q792 _ _ _ (@Oom.Order.step _ _ q798 q797 _ _ rfl) rfl) q796) q799
       have q804 := Oom.fuse_left _ _ _ _ _ _ q790 q798 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q805 := Oom.fuse_left _ _ _ _ _ _ q804 q797 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q806 := Oom.fuse_cancel _ _ _ _ _ _ q805 q792 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q807 := Oom.fuse_both _ _ _ _ _ _ q806 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q808 := Oom.fuse_left _ _ _ _ _ _ q25 q370 (Int.negSucc 9) (Int.negSucc 9) rfl
       have q809 := Oom.fuse_cancel _ _ _ _ _ _ q808 q209 (Int.ofNat 20) (Int.negSucc 19) rfl
       have q810 := Oom.fuse_left _ _ _ _ _ _ q809 q798 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q811 := Oom.fuse_cancel _ _ _ _ _ _ q810 q797 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q812 := Oom.fuse_both _ _ _ _ _ _ q811 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q813 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.H_eq c))
       have q814 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
       let q815 := Oom.V (10 * c.dJ)
       have q816 := Oom.fuse_left _ _ _ _ _ _ q789 q815 (Int.ofNat 1) (Int.ofNat 1) rfl
       let q817 := Oom.V c.dH
       have q818 := Oom.fuse_cancel _ _ _ _ _ _ q816 q817 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q819 := Oom.fuse_both _ _ _ _ _ _ q818 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q820 := Oom.fuse_cancel _ _ _ _ _ _ q784 q815 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q821 := Oom.fuse_both _ _ _ _ _ _ q820 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q822 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
       have q823 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q815 (Oom.dot (Int.ofNat 10) q370 Oom.dotZ))) q822
       have q824 := Oom.fuse_pos _ _ _ _ _ _ q821 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q823
       have q825 := Oom.fuse_neg _ _ _ _ _ _ q819 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q824
       have q826 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q817 (Oom.dot (Int.ofNat 1) q815 Oom.dotZ)))) _ q814 q825
       have q827 := Oom.fuse_cancel _ _ _ _ _ _ q784 q817 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q828 := Oom.fuse_both _ _ _ _ _ _ q827 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q829 := Oom.fuse_pos _ _ _ _ _ _ q828 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q826)
       have q830 := Oom.fuse_left _ _ _ _ _ _ q789 q817 (Int.ofNat 1) (Int.ofNat 1) rfl
       let q831 := Oom.L (2 ^ c.dH)
       have q832 := Oom.fuse_cancel _ _ _ _ _ _ q830 q831 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q833 := Oom.fuse_both _ _ _ _ _ _ q832 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q834 := Oom.fuse_neg _ _ _ _ _ _ q833 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q829
       have q835 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q831 (Oom.dot (Int.ofNat 1) q817 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dH))) q834
       have q836 := Oom.fuse_cancel _ _ _ _ _ _ q784 q831 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q837 := Oom.fuse_both _ _ _ _ _ _ q836 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q838 := Oom.fuse_pos _ _ _ _ _ _ q837 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q835)
       have q839 := Oom.fuse_left _ _ _ _ _ _ q789 q831 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q840 := Oom.fuse_cancel _ _ _ _ _ _ q839 q798 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q841 := Oom.fuse_both _ _ _ _ _ _ q840 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q842 := Oom.fuse_neg _ _ _ _ _ _ q841 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q838
       have q843 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q798 (Oom.dot (Int.ofNat 1) q831 Oom.dotZ)))) _ q813 q842
       have q844 := Oom.fuse_cancel _ _ _ _ _ _ q784 q798 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q845 := Oom.fuse_both _ _ _ _ _ _ q844 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q846 := Oom.fuse_pos _ _ _ _ _ _ q845 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q843)
       have q847 := Oom.fuse_pos _ _ _ _ _ _ q812 rfl rfl rfl true _ q846 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powRow_lo _ _ q791 rfl 20 rfl (@Eq.refl Bool true)))
       have q848 := Oom.fuse_neg _ _ _ _ _ _ q807 rfl rfl rfl false false q847
       have q849 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20) (Int.ofNat 1)
       have q850 := Oom.fuse_right _ _ _ _ _ _ q849 q147 (Int.ofNat 1) (Int.ofNat 20) rfl
       have q851 := Oom.fuse_left _ _ _ _ _ _ q850 q370 (Int.negSucc 9) (Int.negSucc 9) rfl
       have q852 := Oom.fuse_cancel _ _ _ _ _ _ q851 q209 (Int.ofNat 20) (Int.negSucc 0) rfl
       have q853 := Oom.fuse_both _ _ _ _ _ _ q852 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q854 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
       have q855 := Oom.fuse_both _ _ _ _ _ _ q854 q147 (Int.ofNat 20) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999979) rfl
       have q856 := Oom.fuse_cancel _ _ _ _ _ _ q855 q370 (Int.negSucc 9) (Int.ofNat 1) rfl
       have q857 := Oom.fuse_both _ _ _ _ _ _ q856 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q858 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980) (Int.ofNat 1)
       have q859 := Oom.fuse_right _ _ _ _ _ _ q858 q45 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999979999999999999999999) rfl
       have q860 := Oom.fuse_cancel _ _ _ _ _ _ q859 q147 (Int.negSucc 9999999999999999979) (Int.ofNat 1) rfl
       have q861 := Oom.fuse_both _ _ _ _ _ _ q860 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q862 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980000000000000000000) (Int.ofNat 1)
       have q863 := Oom.fuse_right _ _ _ _ _ _ q862 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.negSucc 9999999999999999979999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
       have q864 := Oom.fuse_cancel _ _ _ _ _ _ q863 q45 (Int.negSucc 9999999999999999979999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q865 := Oom.fuse_both _ _ _ _ _ _ q864 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q866 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
         (Int.ofNat 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q867 := Oom.fuse_cancel _ _ _ _ _ _ q866 q3 (Int.negSucc 9999999999999999979999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q868 := @Eq.refl ℤ (Int.negSucc 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q869 := Oom.fuse_both _ _ _ _ _ _ q867 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q868
       have q870 := Oom.fuse_pos _ _ _ _ _ _ q869 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q388
       have q871 := Oom.fuse_pos _ _ _ _ _ _ q865 rfl rfl rfl true _ q870 q394
       have q872 := Oom.fuse_pos _ _ _ _ _ _ q861 rfl rfl rfl true _ q871 q396
       have q873 := Oom.fuse_pos _ _ _ _ _ _ q857 rfl rfl rfl true _ q872 q412
       have q874 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
       have q875 := Oom.fuse_right _ _ _ _ _ _ q19 q147 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q876 := Oom.fuse_left _ _ _ _ _ _ q875 q191 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q877 := Oom.fuse_cancel _ _ _ _ _ _ q876 q209 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q878 := Oom.fuse_both _ _ _ _ _ _ q877 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q879 := Oom.fuse_cancel _ _ _ _ _ _ q25 q147 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q880 := Oom.fuse_cancel _ _ _ _ _ _ q879 q191 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q881 := Oom.fuse_both _ _ _ _ _ _ q880 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q882 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q191 (Oom.dot (Int.ofNat 1) q147 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
       have q883 := Oom.fuse_pos _ _ _ _ _ _ q881 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q882
       have q884 := Oom.fuse_neg _ _ _ _ _ _ q878 rfl rfl rfl false false q883
       have q885 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q209 (Oom.dot (Int.ofNat 1) q191 Oom.dotZ)))) _ q874 q884
       have q886 := Oom.fuse_pos _ _ _ _ _ _ q853 rfl rfl rfl true _ q873 (Oom.FM.Forward.toHolds _ _ q885)
       have q887 := Oom.fuse_cancel _ _ _ _ _ _ q790 q792 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q888 := Oom.fuse_both _ _ _ _ _ _ q887 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q889 := Oom.fuse_neg _ _ _ _ _ _ q888 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q886
       have q890 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q803 q848 q889)
       have q891 := Oom.fuse_cancel _ _ _ _ _ _ q785 q792 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q892 := Oom.fuse_both _ _ _ _ _ _ q891 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q893 := Oom.fuse_pos _ _ _ _ _ _ q892 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q890
       have q894 := Oom.fuse_neg _ _ _ _ _ _ q795 rfl rfl rfl false false q893
       have q895 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q769 (Oom.dot (Int.ofNat 1) q792 Oom.dotZ)))) _ q788 q894
       have q896 := Oom.fuse_pos _ _ _ _ _ _ q787 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q895)
       let q898 := Oom.L q752
       let q899 := Oom.L (Scale.pageCount c)
       have q902 := fun (q897 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q768 (Oom.dot (Int.ofNat 1) q898 (Oom.dot (Int.ofNat 1) q899 Oom.dotZ))))) (q900 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
         (Oom.dot (Int.negSucc 0) q768 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q753)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q768 _ _ _ (@Oom.Order.step _ _ q899 q898 _ _ rfl) rfl) q897) q900
       have q903 := Oom.fuse_right _ _ _ _ _ _ q745 q370 (Int.negSucc 9) (Int.ofNat 10) rfl
       have q904 := Oom.fuse_right _ _ _ _ _ _ q903 q230 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q905 := Oom.fuse_right _ _ _ _ _ _ q904 q229 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q906 := Oom.fuse_right _ _ _ _ _ _ q905 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q907 := Oom.fuse_right _ _ _ _ _ _ q906 q209 (Int.ofNat 7) (Int.negSucc 6) rfl
       have q908 := Oom.fuse_right _ _ _ _ _ _ q907 q228 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q909 := Oom.fuse_left _ _ _ _ _ _ q908 q899 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q910 := Oom.fuse_left _ _ _ _ _ _ q909 q898 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q911 := Oom.fuse_cancel _ _ _ _ _ _ q910 q768 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q912 := Oom.fuse_both _ _ _ _ _ _ q911 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q913 := Oom.fuse_left _ _ _ _ _ _ q25 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q914 := Oom.fuse_left _ _ _ _ _ _ q913 q45 (Int.ofNat 4) (Int.ofNat 4) rfl
       have q915 := Oom.fuse_left _ _ _ _ _ _ q914 q370 (Int.ofNat 10) (Int.ofNat 10) rfl
       have q916 := Oom.fuse_both _ _ _ _ _ _ q915 q230 (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q917 := Oom.fuse_left _ _ _ _ _ _ q916 q229 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q918 := Oom.fuse_cancel _ _ _ _ _ _ q917 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q919 := Oom.fuse_both _ _ _ _ _ _ q918 q209 (Int.negSucc 6) (Int.negSucc 12) (Int.negSucc 19) rfl
       have q920 := Oom.fuse_left _ _ _ _ _ _ q919 q228 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q921 := Oom.fuse_left _ _ _ _ _ _ q920 q899 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q922 := Oom.fuse_cancel _ _ _ _ _ _ q921 q898 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q923 := Oom.fuse_both _ _ _ _ _ _ q922 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q924 := Oom.fuse_cancel _ _ _ _ _ _ q760 q370 (Int.ofNat 10) (Int.negSucc 9) rfl
       have q925 := Oom.fuse_cancel _ _ _ _ _ _ q924 q230 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q926 := Oom.fuse_cancel _ _ _ _ _ _ q925 q229 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q927 := Oom.fuse_cancel _ _ _ _ _ _ q926 q209 (Int.negSucc 19) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 0))
       have q928 := Oom.fuse_cancel _ _ _ _ _ _ q927 q228 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q929 := Oom.fuse_cancel _ _ _ _ _ _ q928 q899 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q930 := Oom.fuse_both _ _ _ _ _ _ q929 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
       have q931 := Oom.fuse_right _ _ _ _ _ _ q903 q230 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q932 := Oom.fuse_right _ _ _ _ _ _ q931 q229 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q933 := Oom.fuse_right _ _ _ _ _ _ q932 q209 (Int.ofNat 20) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
       have q934 := Oom.fuse_right _ _ _ _ _ _ q933 q228 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       let q935 := c.P / c.q / c.T
       let q936 := Oom.L (2 * c.k * q935)
       have q937 := Oom.fuse_left _ _ _ _ _ _ q934 q936 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q938 := Oom.fuse_cancel _ _ _ _ _ _ q937 q899 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q939 := Oom.fuse_both _ _ _ _ _ _ q938 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
       let q941 := Oom.L q935
       let q942 := Oom.L (2 * c.k)
       have q945 := fun (q940 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q936 (Oom.dot (Int.ofNat 1) q941 (Oom.dot (Int.ofNat 1) q942 Oom.dotZ))))) (q943 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
         (Oom.dot (Int.negSucc 0) q936 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q935 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q936 _ _ _ (@Oom.Order.step _ _ q942 q941 _ _ rfl) rfl) q940) q943
       have q946 := Oom.fuse_left _ _ _ _ _ _ q744 q942 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q947 := Oom.fuse_right _ _ _ _ _ _ q946 q45 (Int.negSucc 3) (Int.ofNat 4) rfl
       have q948 := Oom.fuse_right _ _ _ _ _ _ q947 q370 (Int.negSucc 9) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
       have q949 := Oom.fuse_right _ _ _ _ _ _ q948 q230 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q950 := Oom.fuse_right _ _ _ _ _ _ q949 q229 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q951 := Oom.fuse_right _ _ _ _ _ _ q950 q209 (Int.ofNat 20) (Int.negSucc 19) rfl
       have q952 := Oom.fuse_right _ _ _ _ _ _ q951 q228 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q953 := Oom.fuse_left _ _ _ _ _ _ q952 q941 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q954 := Oom.fuse_cancel _ _ _ _ _ _ q953 q936 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q955 := Oom.fuse_both _ _ _ _ _ _ q954 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q956 := Oom.fuse_left _ _ _ _ _ _ q913 q942 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q957 := Oom.fuse_cancel _ _ _ _ _ _ q956 q45 (Int.ofNat 4) (Int.negSucc 3) rfl
       have q958 := Oom.fuse_cancel _ _ _ _ _ _ q957 q370 (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.ofNat 0))
       have q959 := Oom.fuse_cancel _ _ _ _ _ _ q958 q230 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q960 := Oom.fuse_cancel _ _ _ _ _ _ q959 q229 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q961 := Oom.fuse_cancel _ _ _ _ _ _ q960 q209 (Int.negSucc 19) (Int.ofNat 20) rfl
       have q962 := Oom.fuse_cancel _ _ _ _ _ _ q961 q228 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q963 := Oom.fuse_cancel _ _ _ _ _ _ q962 q941 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q964 := Oom.fuse_both _ _ _ _ _ _ q963 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q967 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 * c.k))
       have q969 := fun (q965 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q942 (Oom.dot (Int.ofNat 1) (Oom.L c.k) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ))))) (q966 : Oom.Miss false (Oom.dot
         (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q942 Oom.dotZ))) => And.left q967 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q942 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q965) q966
       have q970 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q971 := Oom.fuse_right _ _ _ _ _ _ q970 q31 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q972 := Oom.fuse_left _ _ _ _ _ _ q971 (Oom.L c.k) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q973 := Oom.fuse_cancel _ _ _ _ _ _ q972 q942 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q974 := Oom.fuse_both _ _ _ _ _ _ q973 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q975 := Oom.fuse_left _ _ _ _ _ _ q25 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
       have q976 := Oom.fuse_cancel _ _ _ _ _ _ q975 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q977 := Oom.fuse_cancel _ _ _ _ _ _ q976 (Oom.L c.k) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q978 := Oom.fuse_both _ _ _ _ _ _ q977 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q979 := Oom.fuse_pos _ _ _ _ _ _ q978 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q25 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
         (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)))) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_leRow _ _
         (@Scale.k_upper c)))
       have q980 := Oom.fuse_neg _ _ _ _ _ _ q974 rfl rfl rfl false false q979
       have q981 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 61)
       have q982 := Oom.fuse_cancel _ _ _ _ _ _ q981 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q983 := Oom.fuse_both _ _ _ _ _ _ q982 Oom.dotU (Int.negSucc 1) (Int.negSucc 58) (Int.negSucc 0) rfl
       have q986 := fun (q984 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q31 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.M_lower c)
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q31 _ _ rfl) q984)
       have q987 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q988 := Oom.fuse_cancel _ _ _ _ _ _ q987 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q989 := Oom.fuse_both _ _ _ _ _ _ q988 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
       have q990 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q991 := Oom.fuse_both _ _ _ _ _ _ q990 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
       have q992 := Oom.fuse_pos _ _ _ _ _ _ q991 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q533
       have q993 := Oom.fuse_neg _ _ _ _ _ _ q989 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q992
       have q994 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q986 q993)
       have q995 := Oom.fuse_pos _ _ _ _ _ _ q983 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q994
       have q996 := Oom.fuse_cancel _ _ _ _ _ _ q744 q942 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q997 := Oom.fuse_both _ _ _ _ _ _ q996 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
       have q998 := Oom.fuse_neg _ _ _ _ _ _ q997 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q995
       have q999 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q969 q980 q998)
       have q1000 := Oom.fuse_cancel _ _ _ _ _ _ q759 q942 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1001 := Oom.fuse_both _ _ _ _ _ _ q1000 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
       have q1002 := Oom.fuse_pos _ _ _ _ _ _ q1001 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q999
       let q1004 := Oom.L (c.P / c.q)
       have q1007 := fun (q1003 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q941 (Oom.dot (Int.negSucc 0) q304 (Oom.dot (Int.ofNat 1) q1004 Oom.dotZ))))) (q1005 : Oom.Miss false (Oom.dot
         (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q941 Oom.dotZ))) => And.left (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ q935)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q941 _ _ _
         (@Oom.Order.step _ _ q1004 q304 _ _ rfl) rfl) q1003) q1005
       have q1008 := Oom.fuse_right _ _ _ _ _ _ q19 q45 (Int.negSucc 3) (Int.ofNat 4) rfl
       have q1009 := Oom.fuse_right _ _ _ _ _ _ q1008 q370 (Int.negSucc 9) (Int.ofNat 10) rfl
       have q1010 := Oom.fuse_right _ _ _ _ _ _ q1009 q230 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1011 := Oom.fuse_right _ _ _ _ _ _ q1010 q229 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1012 := Oom.fuse_right _ _ _ _ _ _ q1011 q209 (Int.ofNat 20) (Int.negSucc 19) rfl
       have q1013 := Oom.fuse_right _ _ _ _ _ _ q1012 q228 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1014 := Oom.fuse_left _ _ _ _ _ _ q1013 q1004 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1015 := Oom.fuse_left _ _ _ _ _ _ q1014 q304 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1016 := Oom.fuse_cancel _ _ _ _ _ _ q1015 q941 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1017 := Oom.fuse_both _ _ _ _ _ _ q1016 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1018 := Oom.fuse_left _ _ _ _ _ _ q257 q370 (Int.ofNat 10) (Int.ofNat 10) rfl
       have q1019 := Oom.fuse_cancel _ _ _ _ _ _ q1018 q230 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1020 := Oom.fuse_left _ _ _ _ _ _ q1019 q229 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1021 := Oom.fuse_left _ _ _ _ _ _ q1020 q209 (Int.negSucc 19) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
       have q1022 := Oom.fuse_left _ _ _ _ _ _ q1021 q228 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1023 := Oom.fuse_left _ _ _ _ _ _ q1022 q1004 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1024 := Oom.fuse_cancel _ _ _ _ _ _ q1023 q304 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1025 := Oom.fuse_both _ _ _ _ _ _ q1024 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1026 := Oom.fuse_cancel _ _ _ _ _ _ q25 q45 (Int.ofNat 4) (Int.negSucc 3) rfl
       have q1027 := Oom.fuse_cancel _ _ _ _ _ _ q1026 q370 (Int.ofNat 10) (Int.negSucc 9) rfl
       have q1028 := Oom.fuse_cancel _ _ _ _ _ _ q1027 q229 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1029 := Oom.fuse_cancel _ _ _ _ _ _ q1028 q209 (Int.negSucc 19) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 0))
       have q1030 := Oom.fuse_cancel _ _ _ _ _ _ q1029 q228 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1031 := Oom.fuse_cancel _ _ _ _ _ _ q1030 q1004 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1032 := Oom.fuse_both _ _ _ _ _ _ q1031 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1036 := fun (q1033 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1004 (Oom.dot (Int.negSucc 0) q769 (Oom.dot (Int.ofNat 1) q302 Oom.dotZ))))) (q1034 : Oom.Miss false (Oom.dot
         (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1004 Oom.dotZ))) => And.left (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ (c.P / c.q))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1004 _ _ _
         (@Oom.Order.step _ _ q302 q769 _ _ rfl) rfl) q1033) q1034
       have q1037 := Oom.fuse_right _ _ _ _ _ _ q1009 q229 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1038 := Oom.fuse_right _ _ _ _ _ _ q1037 q209 (Int.ofNat 20) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
       have q1039 := Oom.fuse_right _ _ _ _ _ _ q1038 q228 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1040 := Oom.fuse_left _ _ _ _ _ _ q1039 q302 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q1041 := Oom.fuse_left _ _ _ _ _ _ q1040 q769 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1042 := Oom.fuse_cancel _ _ _ _ _ _ q1041 q1004 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1043 := Oom.fuse_both _ _ _ _ _ _ q1042 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1044 := Oom.fuse_cancel _ _ _ _ _ _ q257 q370 (Int.ofNat 10) (Int.negSucc 9) rfl
       have q1045 := Oom.fuse_left _ _ _ _ _ _ q1044 q229 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1046 := Oom.fuse_cancel _ _ _ _ _ _ q1045 q209 (Int.negSucc 19) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 0))
       have q1047 := Oom.fuse_left _ _ _ _ _ _ q1046 q228 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1048 := Oom.fuse_left _ _ _ _ _ _ q1047 q302 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1049 := Oom.fuse_cancel _ _ _ _ _ _ q1048 q769 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1050 := Oom.fuse_both _ _ _ _ _ _ q1049 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1051 := Oom.fuse_cancel _ _ _ _ _ _ q1026 q229 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1052 := Oom.fuse_cancel _ _ _ _ _ _ q1051 q228 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1053 := Oom.fuse_cancel _ _ _ _ _ _ q1052 q302 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1054 := Oom.fuse_both _ _ _ _ _ _ q1053 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1055 := Oom.fuse_right _ _ _ _ _ _ q1008 q229 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1056 := Oom.fuse_right _ _ _ _ _ _ q1055 q228 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1057 := Oom.fuse_left _ _ _ _ _ _ q1056 q322 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q1058 := Oom.fuse_cancel _ _ _ _ _ _ q1057 q302 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1059 := Oom.fuse_both _ _ _ _ _ _ q1058 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1063 := fun (q1060 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q322 (Oom.dot (Int.negSucc 0) q332 (Oom.dot (Int.ofNat 1) q333 Oom.dotZ))))) (q1061 : Oom.Miss false (Oom.dot
         (Int.negSucc 0) Oom.dotU q323)) => And.left (@Oom.Laws.L_div_up q321 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q322 _ _ _ (@Oom.Order.step _ _ q333 q332 _ _ rfl) rfl) q1060) q1061
       have q1064 := Oom.fuse_left _ _ _ _ _ _ q1056 q333 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1065 := Oom.fuse_left _ _ _ _ _ _ q1064 q332 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1066 := Oom.fuse_cancel _ _ _ _ _ _ q1065 q322 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1067 := Oom.fuse_both _ _ _ _ _ _ q1066 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1068 := Oom.fuse_left _ _ _ _ _ _ q1026 q229 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1069 := Oom.fuse_left _ _ _ _ _ _ q1068 q228 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1070 := Oom.fuse_left _ _ _ _ _ _ q1069 q333 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q1071 := Oom.fuse_cancel _ _ _ _ _ _ q1070 q332 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1072 := Oom.fuse_both _ _ _ _ _ _ q1071 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1073 := Oom.fuse_cancel _ _ _ _ _ _ q25 q229 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1074 := Oom.fuse_cancel _ _ _ _ _ _ q1073 q228 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1075 := Oom.fuse_cancel _ _ _ _ _ _ q1074 q333 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1076 := Oom.fuse_both _ _ _ _ _ _ q1075 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1080 := fun (q1077 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q333 (Oom.dot (Int.ofNat 1) q228 (Oom.dot (Int.ofNat 1) q357 Oom.dotZ))))) (q1078 : Oom.Miss false (Oom.dot
         (Int.negSucc 0) Oom.dotU q334)) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q321)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q333 _ _ _ (@Oom.Order.step _ _ q357 q228 _ _ rfl) rfl) q1077) q1078
       have q1081 := Oom.fuse_right _ _ _ _ _ _ q19 q229 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1082 := Oom.fuse_left _ _ _ _ _ _ q1081 q357 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1083 := Oom.fuse_cancel _ _ _ _ _ _ q1082 q228 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1084 := Oom.fuse_cancel _ _ _ _ _ _ q1083 q333 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1085 := Oom.fuse_both _ _ _ _ _ _ q1084 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1086 := Oom.fuse_neg _ _ _ _ _ _ q1085 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q1073 q357 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
         (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powTwo_up _ q320 (@Eq.refl ℕ q320))))
       have q1087 := Oom.fuse_left _ _ _ _ _ _ q456 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 199999999999999999999999999999999999999999999999999999) rfl
       have q1088 := Oom.fuse_right _ _ _ _ _ _ q1087 q230 (Int.negSucc 999999999999999999) (Int.negSucc 49999999999999999) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
       have q1089 := Oom.fuse_cancel _ _ _ _ _ _ q1088 q229 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1090 := Oom.fuse_both _ _ _ _ _ _ q1089 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 59))
       have q1091 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000) (Int.ofNat 1)
       have q1092 := Oom.fuse_left _ _ _ _ _ _ q1091 q3 (Int.negSucc 199999999999999999999999999999999999999999999999999999) (Int.negSucc 199999999999999999999999999999999999999999999999999999) rfl
       have q1093 := @Eq.refl ℤ (Int.negSucc 49999999999999999999999999999999999)
       have q1094 := Oom.fuse_right _ _ _ _ _ _ q1092 q370 (Int.negSucc 999999999999999999) (Int.negSucc 49999999999999999999999999999999999) q1093
       have q1095 := Oom.fuse_cancel _ _ _ _ _ _ q1094 q230 (Int.negSucc 49999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1096 := Oom.fuse_both _ _ _ _ _ _ q1095 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
       have q1097 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000) (Int.ofNat 1)
       have q1098 := Oom.fuse_left _ _ _ _ _ _ q1097 q3 (Int.negSucc 199999999999999999999999999999999999999999999999999999) (Int.negSucc 199999999999999999999999999999999999999999999999999999) rfl
       have q1099 := @Eq.refl ℤ (Int.negSucc 49999999999999999999999999999999999999999999999999999)
       have q1100 := Oom.fuse_right _ _ _ _ _ _ q1098 q147 (Int.negSucc 999999999999999999) (Int.negSucc 49999999999999999999999999999999999999999999999999999) q1099
       have q1101 := Oom.fuse_cancel _ _ _ _ _ _ q1100 q370 (Int.negSucc 49999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1102 := Oom.fuse_both _ _ _ _ _ _ q1101 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
       have q1103 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
       have q1104 := @Eq.refl ℤ (Int.negSucc 199999999999999999999999999999999999999999999999999999)
       have q1105 := Oom.fuse_left _ _ _ _ _ _ q1103 q3 (Int.negSucc 199999999999999999999999999999999999999999999999999999) (Int.negSucc 199999999999999999999999999999999999999999999999999999) q1104
       have q1106 := @Eq.refl ℤ (Int.negSucc 49999999999999999999999999999999999999999999999999999999999999999999999)
       have q1107 := Oom.fuse_right _ _ _ _ _ _ q1105 q45 (Int.negSucc 999999999999999999) (Int.negSucc 49999999999999999999999999999999999999999999999999999999999999999999999) q1106
       have q1108 := Oom.fuse_cancel _ _ _ _ _ _ q1107 q147 (Int.negSucc 49999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1109 := Oom.fuse_both _ _ _ _ _ _ q1108 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
       have q1110 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
       have q1111 := @Eq.refl ℤ (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000199999999999999999999999999999999999999999999999999999)
       have q1112 := Oom.fuse_both _ _ _ _ _ _ q1110 q3 (Int.negSucc 199999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000199999999999999999999999999999999999999999999999999999) q1111
       have q1113 := Oom.fuse_cancel _ _ _ _ _ _ q1112 q45 (Int.negSucc 49999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1114 := Oom.fuse_both _ _ _ _ _ _ q1113 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
       have q1115 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000)
         (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000003)
       have q1116 := Oom.fuse_cancel _ _ _ _ _ _ q1115 q3 (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000199999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
         (@Eq.refl ℤ (Int.ofNat 0))
       have q1117 := @Eq.refl ℤ (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000002)
       have q1118 := Oom.fuse_both _ _ _ _ _ _ q1116 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1117
       have q1119 := Oom.fuse_pos _ _ _ _ _ _ q1118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q388
       have q1120 := Oom.fuse_pos _ _ _ _ _ _ q1114 rfl rfl rfl true _ q1119 q394
       have q1121 := Oom.fuse_pos _ _ _ _ _ _ q1109 rfl rfl rfl true _ q1120 q396
       have q1122 := Oom.fuse_pos _ _ _ _ _ _ q1102 rfl rfl rfl true _ q1121 q412
       have q1123 := Oom.fuse_pos _ _ _ _ _ _ q1096 rfl rfl rfl true _ q1122 q428
       have q1124 := Oom.fuse_pos _ _ _ _ _ _ q1090 rfl rfl rfl true _ q1123 q444
       have q1125 := Oom.fuse_left _ _ _ _ _ _ q542 q229 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1126 := Oom.fuse_cancel _ _ _ _ _ _ q1125 q228 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1127 := Oom.fuse_both _ _ _ _ _ _ q1126 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) (@Eq.refl ℤ (Int.negSucc 59))
       have q1128 := Oom.fuse_pos _ _ _ _ _ _ q1127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1124 q552
       have q1129 := Oom.fuse_right _ _ _ _ _ _ q1081 q228 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1130 := Oom.fuse_cancel _ _ _ _ _ _ q1129 q333 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1131 := Oom.fuse_both _ _ _ _ _ _ q1130 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1132 := Oom.fuse_neg _ _ _ _ _ _ q1131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1128
       have q1133 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1080 q1086 q1132)
       have q1134 := Oom.fuse_pos _ _ _ _ _ _ q1076 rfl rfl rfl true _ Oom.miss_zero q1133
       have q1135 := Oom.fuse_pos _ _ _ _ _ _ q1072 rfl rfl rfl true _ q1134 (Oom.FM.Forward.toHolds _ _ q619)
       have q1136 := Oom.fuse_neg _ _ _ _ _ _ q1067 rfl rfl rfl false false q1135
       have q1137 := Oom.fuse_pos _ _ _ _ _ _ q706 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ q148 _ q713 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q46 _ q718 (@Eq.refl Bool true)
         (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q4 _ q722 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q388) q394) q396) q412
       have q1138 := Oom.fuse_pos _ _ _ _ _ _ q699 rfl rfl rfl true _ q1137 q428
       have q1139 := Oom.fuse_pos _ _ _ _ _ _ q692 rfl rfl rfl true _ q1138 q444
       have q1140 := Oom.fuse_pos _ _ _ _ _ _ q686 rfl rfl rfl true _ q1139 q552
       have q1141 := Oom.fuse_cancel _ _ _ _ _ _ q1056 q322 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1142 := Oom.fuse_both _ _ _ _ _ _ q1141 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1143 := Oom.fuse_neg _ _ _ _ _ _ q1142 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1140
       have q1144 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1063 q1136 q1143)
       have q1145 := Oom.fuse_cancel _ _ _ _ _ _ q1052 q322 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1146 := Oom.fuse_both _ _ _ _ _ _ q1145 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1147 := Oom.fuse_pos _ _ _ _ _ _ q1146 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1144
       have q1148 := Oom.fuse_neg _ _ _ _ _ _ q1059 rfl rfl rfl false false q1147
       have q1149 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q302 (Oom.dot (Int.ofNat 1) q322 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Scale.P_eq c))) q1148
       have q1150 := Oom.fuse_pos _ _ _ _ _ _ q1054 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1149)
       have q1153 := fun (q1151 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q769 q800))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.q_eq c))) (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ q792 q769 _ q800 rfl) q1151)
       have q1154 := Oom.fuse_right _ _ _ _ _ _ q19 q370 (Int.negSucc 9) (Int.ofNat 10) rfl
       have q1155 := Oom.fuse_right _ _ _ _ _ _ q1154 q209 (Int.ofNat 20) (Int.negSucc 19) rfl
       have q1156 := Oom.fuse_left _ _ _ _ _ _ q1155 q792 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1157 := Oom.fuse_cancel _ _ _ _ _ _ q1156 q769 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1158 := Oom.fuse_both _ _ _ _ _ _ q1157 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1159 := Oom.fuse_cancel _ _ _ _ _ _ q25 q370 (Int.ofNat 10) (Int.negSucc 9) rfl
       have q1160 := Oom.fuse_cancel _ _ _ _ _ _ q1159 q209 (Int.negSucc 19) (Int.ofNat 20) rfl
       have q1161 := Oom.fuse_cancel _ _ _ _ _ _ q1160 q792 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1162 := Oom.fuse_both _ _ _ _ _ _ q1161 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       let q1165 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q797 Oom.dotZ)
       have q1166 := Oom.binary_eq _ _ (Scale.H_eq c) (Binary.pow c.dH q337)
       have q1168 := fun (q1163 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q792 (Oom.dot (Int.ofNat 1) q797 (Oom.dot (Int.negSucc 0) q798 Oom.dotZ))))) (q1164 : Oom.Miss false q1165) =>
         Oom.Laws.L_div_exact _ _ _ rfl q1166 (Binary.pow 20 q338) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q792 _ _ _ (@Oom.Order.step _ _ q798 q797 _ _ rfl) rfl) q1163) q1164
       have q1169 := Oom.fuse_left _ _ _ _ _ _ q1155 q798 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1170 := Oom.fuse_left _ _ _ _ _ _ q1169 q797 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q1171 := Oom.fuse_cancel _ _ _ _ _ _ q1170 q792 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1172 := Oom.fuse_both _ _ _ _ _ _ q1171 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1173 := Oom.fuse_left _ _ _ _ _ _ q25 q370 (Int.ofNat 10) (Int.ofNat 10) rfl
       have q1174 := Oom.fuse_cancel _ _ _ _ _ _ q1173 q209 (Int.negSucc 19) (Int.ofNat 20) rfl
       have q1175 := Oom.fuse_left _ _ _ _ _ _ q1174 q798 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1176 := Oom.fuse_cancel _ _ _ _ _ _ q1175 q797 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1177 := Oom.fuse_both _ _ _ _ _ _ q1176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1180 := fun (q1178 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q798 (Oom.dot (Int.negSucc 0) q831 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.H_eq c)))
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q831 q798 _ _ rfl) q1178)
       have q1183 := fun (q1181 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q817 (Oom.dot (Int.negSucc 0) q815 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.dH_eq c)))
         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q815 q817 _ _ rfl) q1181)
       have q1184 := Oom.fuse_left _ _ _ _ _ _ q1154 q815 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1185 := Oom.fuse_cancel _ _ _ _ _ _ q1184 q817 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1186 := Oom.fuse_both _ _ _ _ _ _ q1185 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1187 := Oom.fuse_cancel _ _ _ _ _ _ q1159 q815 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1188 := Oom.fuse_both _ _ _ _ _ _ q1187 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1189 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
       have q1190 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q815 (Oom.dot (Int.negSucc 9) q370 Oom.dotZ))) q1189
       have q1191 := Oom.fuse_pos _ _ _ _ _ _ q1188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1190
       have q1192 := Oom.fuse_neg _ _ _ _ _ _ q1186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1191
       have q1193 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1183 q1192)
       have q1194 := Oom.fuse_cancel _ _ _ _ _ _ q1159 q817 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1195 := Oom.fuse_both _ _ _ _ _ _ q1194 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1196 := Oom.fuse_pos _ _ _ _ _ _ q1195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1193
       have q1197 := Oom.fuse_left _ _ _ _ _ _ q1154 q817 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1198 := Oom.fuse_cancel _ _ _ _ _ _ q1197 q831 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1199 := Oom.fuse_both _ _ _ _ _ _ q1198 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1200 := Oom.fuse_neg _ _ _ _ _ _ q1199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1196
       have q1201 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q831 (Oom.dot (Int.negSucc 0) q817 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dH))) q1200
       have q1202 := Oom.fuse_cancel _ _ _ _ _ _ q1159 q831 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1203 := Oom.fuse_both _ _ _ _ _ _ q1202 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1204 := Oom.fuse_pos _ _ _ _ _ _ q1203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1201)
       have q1205 := Oom.fuse_left _ _ _ _ _ _ q1154 q831 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1206 := Oom.fuse_cancel _ _ _ _ _ _ q1205 q798 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1207 := Oom.fuse_both _ _ _ _ _ _ q1206 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1208 := Oom.fuse_neg _ _ _ _ _ _ q1207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1204
       have q1209 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1180 q1208)
       have q1210 := Oom.fuse_cancel _ _ _ _ _ _ q1159 q798 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1211 := Oom.fuse_both _ _ _ _ _ _ q1210 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1212 := Oom.fuse_pos _ _ _ _ _ _ q1211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1209
       have q1213 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q791) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
       have q1214 := Oom.fuse_cancel _ _ _ _ _ _ q849 (Oom.L n) (Int.negSucc 19) (Int.ofNat 1) rfl
       have q1215 := Oom.fuse_both _ _ _ _ _ _ q1214 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q1216 := Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ np))
       have q1217 := Oom.fuse_pos _ _ _ _ _ _ q1215 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1216
       have q1220 := fun (q1218 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q209 (Oom.dot (Int.negSucc 0) (Oom.L (n + l)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ fits (@Oom.Order.restore _ _ _ _
         (@Oom.Order.step _ _ _ q209 _ _ rfl) q1218)
       have q1221 := Oom.fuse_right _ _ _ _ _ _ q19 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1222 := Oom.fuse_left _ _ _ _ _ _ q1221 (Oom.L (n + l)) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1223 := Oom.fuse_cancel _ _ _ _ _ _ q1222 q209 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1224 := Oom.fuse_both _ _ _ _ _ _ q1223 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1225 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (n + l)))
       have q1226 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (n + l)) (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ))) q1225
       have q1227 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1228 := Oom.fuse_cancel _ _ _ _ _ _ q1227 (Oom.L (n + l)) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1229 := Oom.fuse_both _ _ _ _ _ _ q1228 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1230 := Oom.fuse_pos _ _ _ _ _ _ q1229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1226
       have q1231 := Oom.fuse_neg _ _ _ _ _ _ q1224 rfl rfl rfl false false q1230
       have q1232 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1220 q1231)
       have q1233 := Oom.fuse_right _ _ _ _ _ _ q849 (Oom.L n) (Int.negSucc 0) (Int.negSucc 19) rfl
       have q1234 := Oom.fuse_cancel _ _ _ _ _ _ q1233 q209 (Int.negSucc 19) (Int.ofNat 1) rfl
       have q1235 := Oom.fuse_both _ _ _ _ _ _ q1234 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q1236 := Oom.fuse_pos _ _ _ _ _ _ q1235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1217 q1232
       have q1237 := Oom.fuse_right _ _ _ _ _ _ q19 q209 (Int.ofNat 20) (Int.negSucc 19) rfl
       have q1238 := Oom.fuse_cancel _ _ _ _ _ _ q1237 q797 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1239 := Oom.fuse_both _ _ _ _ _ _ q1238 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q1240 := Oom.fuse_neg _ _ _ _ _ _ q1239 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1236
       have q1241 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q797 (Oom.dot (Int.ofNat 20) q209 Oom.dotZ)))) (Oom.Miss false q1165) _ q1213 (@Oom.FM.Forward.trivialImp _) q1240
       have q1242 := Oom.fuse_pos _ _ _ _ _ _ q1177 rfl rfl rfl true _ q1212 (Oom.FM.Forward.toHolds _ _ q1241)
       have q1243 := Oom.fuse_neg _ _ _ _ _ _ q1172 rfl rfl rfl false false q1242
       have q1244 := Oom.fuse_right _ _ _ _ _ _ q25 q209 (Int.negSucc 19) (Int.negSucc 19) rfl
       have q1245 := Oom.fuse_cancel _ _ _ _ _ _ q1244 q797 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1246 := Oom.fuse_both _ _ _ _ _ _ q1245 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q1247 := Oom.fuse_pos _ _ _ _ _ _ q1215 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1216
       have q1248 := Oom.fuse_pos _ _ _ _ _ _ q1235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1247 q1232
       have q1249 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q791) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
       have q1250 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q797 (Oom.dot (Int.negSucc 19) q209 Oom.dotZ))) q1249
       have q1251 := Oom.fuse_pos _ _ _ _ _ _ q1246 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1248 q1250
       have q1252 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q792 (Oom.dot (Int.ofNat 20) q209 (Oom.dot (Int.negSucc 9) q370 Oom.dotZ))))) _ q1251
       have q1253 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1168 q1243 q1252)
       have q1254 := Oom.fuse_pos _ _ _ _ _ _ q1162 rfl rfl rfl true _ Oom.miss_zero q1253
       have q1255 := Oom.fuse_neg _ _ _ _ _ _ q1158 rfl rfl rfl false false q1254
       have q1256 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1153 q1255)
       have q1257 := Oom.fuse_pos _ _ _ _ _ _ q1050 rfl rfl rfl true _ q1150 q1256
       have q1258 := Oom.fuse_neg _ _ _ _ _ _ q1043 rfl rfl rfl false false q1257
       have q1259 := Oom.fuse_left _ _ _ _ _ _ q683 q370 (Int.ofNat 10) (Int.ofNat 10) rfl
       have q1260 := Oom.fuse_left _ _ _ _ _ _ q1259 q229 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1261 := Oom.fuse_left _ _ _ _ _ _ q1260 q209 (Int.negSucc 19) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
       have q1262 := Oom.fuse_cancel _ _ _ _ _ _ q1261 q228 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1263 := Oom.fuse_both _ _ _ _ _ _ q1262 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
       have q1264 := Oom.fuse_left _ _ _ _ _ _ q849 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) rfl
       have q1265 := Oom.fuse_left _ _ _ _ _ _ q1264 q45 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
       have q1266 := Oom.fuse_left _ _ _ _ _ _ q1265 q370 (Int.ofNat 10) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
       have q1267 := Oom.fuse_left _ _ _ _ _ _ q1266 q229 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1268 := Oom.fuse_right _ _ _ _ _ _ q1267 (Oom.L n) (Int.negSucc 0) (Int.negSucc 19) rfl
       have q1269 := Oom.fuse_cancel _ _ _ _ _ _ q1268 q209 (Int.negSucc 19) (Int.ofNat 1) rfl
       have q1270 := Oom.fuse_both _ _ _ _ _ _ q1269 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
       have q1271 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
       have q1272 := Oom.fuse_left _ _ _ _ _ _ q1271 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 1999999999999999999999999999999999999999999999999999999) rfl
       have q1273 := Oom.fuse_left _ _ _ _ _ _ q1272 q45 (Int.ofNat 4) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 4))
       have q1274 := Oom.fuse_left _ _ _ _ _ _ q1273 q370 (Int.ofNat 10) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 10))
       have q1275 := Oom.fuse_right _ _ _ _ _ _ q1274 q230 (Int.negSucc 999999999999999999) (Int.negSucc 499999999999999999) rfl
       have q1276 := Oom.fuse_cancel _ _ _ _ _ _ q1275 q229 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1277 := Oom.fuse_both _ _ _ _ _ _ q1276 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 29) rfl
       have q1278 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000) (Int.ofNat 1)
       have q1279 := Oom.fuse_left _ _ _ _ _ _ q1278 q3 (Int.negSucc 1999999999999999999999999999999999999999999999999999999) (Int.negSucc 1999999999999999999999999999999999999999999999999999999) rfl
       have q1280 := Oom.fuse_left _ _ _ _ _ _ q1279 q45 (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
       have q1281 := @Eq.refl ℤ (Int.negSucc 499999999999999999999999999999999994)
       have q1282 := Oom.fuse_both _ _ _ _ _ _ q1280 q370 (Int.ofNat 5) (Int.negSucc 999999999999999999) (Int.negSucc 499999999999999999999999999999999994) q1281
       have q1283 := Oom.fuse_cancel _ _ _ _ _ _ q1282 q230 (Int.negSucc 499999999999999999) (Int.ofNat 1) rfl
       have q1284 := Oom.fuse_both _ _ _ _ _ _ q1283 Oom.dotU (Int.negSucc 29) (Int.ofNat 0) (Int.negSucc 29) rfl
       have q1285 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 499999999999999999999999999999999995) (Int.ofNat 2)
       have q1286 := Oom.fuse_left _ _ _ _ _ _ q1285 q3 (Int.negSucc 1999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
       have q1287 := Oom.fuse_left _ _ _ _ _ _ q1286 q45 (Int.ofNat 2) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 2))
       have q1288 := @Eq.refl ℤ (Int.negSucc 499999999999999999999999999999999994999999999999999999)
       have q1289 := Oom.fuse_right _ _ _ _ _ _ q1287 q147 (Int.negSucc 999999999999999999) (Int.negSucc 249999999999999999999999999999999997499999999999999999) q1288
       have q1290 := Oom.fuse_cancel _ _ _ _ _ _ q1289 q370 (Int.negSucc 499999999999999999999999999999999994) (Int.ofNat 1) rfl
       have q1291 := Oom.fuse_both _ _ _ _ _ _ q1290 Oom.dotU (Int.negSucc 29) (Int.ofNat 0) (Int.negSucc 14) rfl
       have q1292 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 249999999999999999999999999999999997500000000000000000) (Int.ofNat 1)
       have q1293 := Oom.fuse_left _ _ _ _ _ _ q1292 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) q708
       have q1294 := @Eq.refl ℤ (Int.negSucc 249999999999999999999999999999999997499999999999999999999999999999999998)
       have q1295 := Oom.fuse_both _ _ _ _ _ _ q1293 q45 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 249999999999999999999999999999999997499999999999999999999999999999999998) q1294
       have q1296 := Oom.fuse_cancel _ _ _ _ _ _ q1295 q147 (Int.negSucc 249999999999999999999999999999999997499999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1297 := Oom.fuse_both _ _ _ _ _ _ q1296 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 14) rfl
       have q1298 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 249999999999999999999999999999999997499999999999999999999999999999999999) (Int.ofNat 15)
       have q1299 := @Eq.refl ℤ (Int.negSucc 249999999999999999999999999999999997499999999999999999999999999999999999000000000000000000999999999999999999999999999999999999999999999999999999)
       have q1300 := Oom.fuse_both _ _ _ _ _ _ q1298 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.negSucc 16666666666666666666666666666666666499999999999999999999999999999999999933333333333333333399999999999999999999999999999999999999999999999999999) q1299
       have q1301 := Oom.fuse_cancel _ _ _ _ _ _ q1300 q45 (Int.negSucc 249999999999999999999999999999999997499999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1302 := Oom.fuse_both _ _ _ _ _ _ q1301 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 14))
       have q1303 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 16666666666666666666666666666666666499999999999999999999999999999999999933333333333333333400000000000000000000000000000000000000000000000000000)
         (Int.ofNat 16666666666666666666666666666666666499999999999999999999999999999999999933333333333333333400000000000000000000000000000000000000000000000000000000000000000000001)
       have q1304 := Oom.fuse_cancel _ _ _ _ _ _ q1303 q3 (Int.negSucc 16666666666666666666666666666666666499999999999999999999999999999999999933333333333333333399999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
         (@Eq.refl ℤ (Int.ofNat 0))
       have q1305 := @Eq.refl ℤ (Int.negSucc 16666666666666666666666666666666666499999999999999999999999999999999999933333333333333333400000000000000000000000000000000000000000000000000000000000000000000000)
       have q1306 := Oom.fuse_both _ _ _ _ _ _ q1304 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1305
       have q1307 := Oom.fuse_pos _ _ _ _ _ _ q1306 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q388
       have q1308 := Oom.fuse_pos _ _ _ _ _ _ q1302 rfl rfl rfl true _ q1307 q394
       have q1309 := Oom.fuse_pos _ _ _ _ _ _ q1297 rfl rfl rfl true _ q1308 q396
       have q1310 := Oom.fuse_pos _ _ _ _ _ _ q1291 rfl rfl rfl true _ q1309 q412
       have q1311 := Oom.fuse_pos _ _ _ _ _ _ q1284 rfl rfl rfl true _ q1310 q428
       have q1312 := Oom.fuse_pos _ _ _ _ _ _ q1277 rfl rfl rfl true _ q1311 q444
       have q1313 := Oom.fuse_cancel _ _ _ _ _ _ q1267 (Oom.L n) (Int.negSucc 19) (Int.ofNat 1) rfl
       have q1314 := Oom.fuse_both _ _ _ _ _ _ q1313 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) (@Eq.refl ℤ (Int.negSucc 59))
       have q1315 := Oom.fuse_pos _ _ _ _ _ _ q1314 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1312 q1216
       have q1316 := Oom.fuse_pos _ _ _ _ _ _ q1270 rfl rfl rfl true _ q1315 q1232
       have q1317 := Oom.fuse_pos _ _ _ _ _ _ q1263 rfl rfl rfl true _ q1316 q552
       have q1318 := Oom.fuse_cancel _ _ _ _ _ _ q1039 q1004 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1319 := Oom.fuse_both _ _ _ _ _ _ q1318 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1320 := Oom.fuse_neg _ _ _ _ _ _ q1319 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1317
       have q1321 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1036 q1258 q1320)
       have q1322 := Oom.fuse_pos _ _ _ _ _ _ q1032 rfl rfl rfl true _ Oom.miss_zero q1321
       have q1323 := Oom.fuse_pos _ _ _ _ _ _ q1025 rfl rfl rfl true _ q1322 q648
       have q1324 := Oom.fuse_neg _ _ _ _ _ _ q1017 rfl rfl rfl false false q1323
       have q1325 := Oom.fuse_left _ _ _ _ _ _ q1259 q230 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1326 := Oom.fuse_left _ _ _ _ _ _ q1325 q229 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1327 := Oom.fuse_left _ _ _ _ _ _ q1326 q209 (Int.negSucc 19) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
       have q1328 := Oom.fuse_cancel _ _ _ _ _ _ q1327 q228 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1329 := Oom.fuse_both _ _ _ _ _ _ q1328 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
       have q1330 := Oom.fuse_left _ _ _ _ _ _ q1266 q230 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1331 := Oom.fuse_left _ _ _ _ _ _ q1330 q229 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1332 := Oom.fuse_right _ _ _ _ _ _ q1331 (Oom.L n) (Int.negSucc 0) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
       have q1333 := Oom.fuse_cancel _ _ _ _ _ _ q1332 q209 (Int.negSucc 19) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1334 := Oom.fuse_both _ _ _ _ _ _ q1333 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
       have q1335 := Oom.fuse_left _ _ _ _ _ _ q25 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) rfl
       have q1336 := Oom.fuse_left _ _ _ _ _ _ q1335 q45 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
       have q1337 := Oom.fuse_left _ _ _ _ _ _ q1336 q370 (Int.ofNat 10) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
       have q1338 := Oom.fuse_both _ _ _ _ _ _ q1337 q230 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998) (@Eq.refl ℤ (Int.negSucc 999999999999999998))
       have q1339 := Oom.fuse_cancel _ _ _ _ _ _ q1338 q229 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1340 := Oom.fuse_both _ _ _ _ _ _ q1339 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) rfl
       have q1341 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999) (Int.ofNat 2)
       have q1342 := Oom.fuse_left _ _ _ _ _ _ q1341 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 1999999999999999999999999999999999999999999999999999999) rfl
       have q1343 := Oom.fuse_left _ _ _ _ _ _ q1342 q45 (Int.ofNat 4) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 4))
       have q1344 := @Eq.refl ℤ (Int.negSucc 999999999999999998999999999999999989)
       have q1345 := Oom.fuse_both _ _ _ _ _ _ q1343 q370 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 499999999999999999499999999999999994) q1344
       have q1346 := Oom.fuse_cancel _ _ _ _ _ _ q1345 q230 (Int.negSucc 999999999999999998) (Int.ofNat 1) rfl
       have q1347 := Oom.fuse_both _ _ _ _ _ _ q1346 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 29) rfl
       have q1348 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 499999999999999999499999999999999995) (Int.ofNat 2)
       have q1349 := Oom.fuse_left _ _ _ _ _ _ q1348 q3 (Int.negSucc 1999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
       have q1350 := Oom.fuse_left _ _ _ _ _ _ q1349 q45 (Int.ofNat 2) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 2))
       have q1351 := @Eq.refl ℤ (Int.negSucc 499999999999999999499999999999999994999999999999999999)
       have q1352 := Oom.fuse_right _ _ _ _ _ _ q1350 q147 (Int.negSucc 999999999999999999) (Int.negSucc 249999999999999999749999999999999997499999999999999999) q1351
       have q1353 := Oom.fuse_cancel _ _ _ _ _ _ q1352 q370 (Int.negSucc 499999999999999999499999999999999994) (Int.ofNat 1) rfl
       have q1354 := Oom.fuse_both _ _ _ _ _ _ q1353 Oom.dotU (Int.negSucc 29) (Int.ofNat 0) (Int.negSucc 14) rfl
       have q1355 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 249999999999999999749999999999999997500000000000000000) (Int.ofNat 1)
       have q1356 := Oom.fuse_left _ _ _ _ _ _ q1355 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) q708
       have q1357 := @Eq.refl ℤ (Int.negSucc 249999999999999999749999999999999997499999999999999999999999999999999998)
       have q1358 := Oom.fuse_both _ _ _ _ _ _ q1356 q45 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 249999999999999999749999999999999997499999999999999999999999999999999998) q1357
       have q1359 := Oom.fuse_cancel _ _ _ _ _ _ q1358 q147 (Int.negSucc 249999999999999999749999999999999997499999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1360 := Oom.fuse_both _ _ _ _ _ _ q1359 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 14) rfl
       have q1361 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 249999999999999999749999999999999997499999999999999999999999999999999999) (Int.ofNat 5)
       have q1362 := @Eq.refl ℤ (Int.negSucc 249999999999999999749999999999999997499999999999999999999999999999999999000000000000000000999999999999999999999999999999999999999999999999999999)
       have q1363 := Oom.fuse_both _ _ _ _ _ _ q1361 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.negSucc 49999999999999999949999999999999999499999999999999999999999999999999999800000000000000000199999999999999999999999999999999999999999999999999999) q1362
       have q1364 := Oom.fuse_cancel _ _ _ _ _ _ q1363 q45 (Int.negSucc 249999999999999999749999999999999997499999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1365 := Oom.fuse_both _ _ _ _ _ _ q1364 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 14))
       have q1366 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 49999999999999999949999999999999999499999999999999999999999999999999999800000000000000000200000000000000000000000000000000000000000000000000000)
         (Int.ofNat 49999999999999999949999999999999999499999999999999999999999999999999999800000000000000000200000000000000000000000000000000000000000000000000000000000000000000003)
       have q1367 := Oom.fuse_cancel _ _ _ _ _ _ q1366 q3 (Int.negSucc 49999999999999999949999999999999999499999999999999999999999999999999999800000000000000000199999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
         (@Eq.refl ℤ (Int.ofNat 0))
       have q1368 := @Eq.refl ℤ (Int.negSucc 49999999999999999949999999999999999499999999999999999999999999999999999800000000000000000200000000000000000000000000000000000000000000000000000000000000000000002)
       have q1369 := Oom.fuse_both _ _ _ _ _ _ q1367 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1368
       have q1370 := Oom.fuse_pos _ _ _ _ _ _ q1369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q388
       have q1371 := Oom.fuse_pos _ _ _ _ _ _ q1365 rfl rfl rfl true _ q1370 q394
       have q1372 := Oom.fuse_pos _ _ _ _ _ _ q1360 rfl rfl rfl true _ q1371 q396
       have q1373 := Oom.fuse_pos _ _ _ _ _ _ q1354 rfl rfl rfl true _ q1372 q412
       have q1374 := Oom.fuse_pos _ _ _ _ _ _ q1347 rfl rfl rfl true _ q1373 q428
       have q1375 := Oom.fuse_pos _ _ _ _ _ _ q1340 rfl rfl rfl true _ q1374 q444
       have q1376 := Oom.fuse_cancel _ _ _ _ _ _ q1331 (Oom.L n) (Int.negSucc 19) (Int.ofNat 1) rfl
       have q1377 := Oom.fuse_both _ _ _ _ _ _ q1376 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 59) (@Eq.refl ℤ (Int.negSucc 59))
       have q1378 := Oom.fuse_pos _ _ _ _ _ _ q1377 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1375 q1216
       have q1379 := Oom.fuse_pos _ _ _ _ _ _ q1334 rfl rfl rfl true _ q1378 q1232
       have q1380 := Oom.fuse_pos _ _ _ _ _ _ q1329 rfl rfl rfl true _ q1379 q552
       have q1381 := Oom.fuse_cancel _ _ _ _ _ _ q1013 q941 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1382 := Oom.fuse_both _ _ _ _ _ _ q1381 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1383 := Oom.fuse_neg _ _ _ _ _ _ q1382 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1380
       have q1384 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1007 q1324 q1383)
       have q1385 := Oom.fuse_pos _ _ _ _ _ _ q964 rfl rfl rfl true _ q1002 q1384
       have q1386 := Oom.fuse_neg _ _ _ _ _ _ q955 rfl rfl rfl false false q1385
       have q1387 := Oom.fuse_left _ _ _ _ _ _ q542 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1388 := Oom.fuse_left _ _ _ _ _ _ q1387 q45 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
       have q1389 := Oom.fuse_left _ _ _ _ _ _ q1388 q370 (Int.ofNat 10) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
       have q1390 := Oom.fuse_left _ _ _ _ _ _ q1389 q230 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q1391 := Oom.fuse_left _ _ _ _ _ _ q1390 q229 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1392 := Oom.fuse_left _ _ _ _ _ _ q1391 q209 (Int.negSucc 19) (Int.negSucc 19) rfl
       have q1393 := Oom.fuse_cancel _ _ _ _ _ _ q1392 q228 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1394 := Oom.fuse_both _ _ _ _ _ _ q1393 Oom.dotU (Int.negSucc 1) (Int.negSucc 58) (Int.negSucc 60) rfl
       have q1395 := Oom.fuse_left _ _ _ _ _ _ q1264 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1396 := Oom.fuse_left _ _ _ _ _ _ q1395 q45 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
       have q1397 := Oom.fuse_left _ _ _ _ _ _ q1396 q370 (Int.ofNat 10) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
       have q1398 := Oom.fuse_left _ _ _ _ _ _ q1397 q230 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q1399 := Oom.fuse_left _ _ _ _ _ _ q1398 q229 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1400 := Oom.fuse_right _ _ _ _ _ _ q1399 (Oom.L n) (Int.negSucc 0) (Int.negSucc 19) rfl
       have q1401 := Oom.fuse_cancel _ _ _ _ _ _ q1400 q209 (Int.negSucc 19) (Int.ofNat 1) rfl
       have q1402 := Oom.fuse_both _ _ _ _ _ _ q1401 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
       have q1403 := Oom.fuse_left _ _ _ _ _ _ q1335 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1404 := Oom.fuse_left _ _ _ _ _ _ q1403 q45 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
       have q1405 := Oom.fuse_left _ _ _ _ _ _ q1404 q370 (Int.ofNat 10) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
       have q1406 := Oom.fuse_both _ _ _ _ _ _ q1405 q230 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998) (@Eq.refl ℤ (Int.negSucc 999999999999999998))
       have q1407 := Oom.fuse_cancel _ _ _ _ _ _ q1406 q229 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1408 := Oom.fuse_both _ _ _ _ _ _ q1407 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
       have q1409 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999) (Int.ofNat 1)
       have q1410 := Oom.fuse_left _ _ _ _ _ _ q1409 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) rfl
       have q1411 := Oom.fuse_left _ _ _ _ _ _ q1410 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1412 := Oom.fuse_left _ _ _ _ _ _ q1411 q45 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
       have q1413 := Oom.fuse_both _ _ _ _ _ _ q1412 q370 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998999999999999999989) rfl
       have q1414 := Oom.fuse_cancel _ _ _ _ _ _ q1413 q230 (Int.negSucc 999999999999999998) (Int.ofNat 1) rfl
       have q1415 := Oom.fuse_both _ _ _ _ _ _ q1414 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
       have q1416 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999998999999999999999990) (Int.ofNat 1)
       have q1417 := Oom.fuse_left _ _ _ _ _ _ q1416 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) rfl
       have q1418 := Oom.fuse_left _ _ _ _ _ _ q1417 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1419 := Oom.fuse_left _ _ _ _ _ _ q1418 q45 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
       have q1420 := Oom.fuse_right _ _ _ _ _ _ q1419 q147 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998999999999999999989999999999999999999) rfl
       have q1421 := Oom.fuse_cancel _ _ _ _ _ _ q1420 q370 (Int.negSucc 999999999999999998999999999999999989) (Int.ofNat 1) rfl
       have q1422 := Oom.fuse_both _ _ _ _ _ _ q1421 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
       have q1423 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999998999999999999999990000000000000000000) (Int.ofNat 1)
       have q1424 := @Eq.refl ℤ (Int.negSucc 3999999999999999999999999999999999999999999999999999999)
       have q1425 := Oom.fuse_left _ _ _ _ _ _ q1423 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) q1424
       have q1426 := Oom.fuse_left _ _ _ _ _ _ q1425 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1427 := @Eq.refl ℤ (Int.negSucc 999999999999999998999999999999999989999999999999999999999999999999999995)
       have q1428 := Oom.fuse_both _ _ _ _ _ _ q1426 q45 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999998999999999999999989999999999999999999999999999999999995) q1427
       have q1429 := Oom.fuse_cancel _ _ _ _ _ _ q1428 q147 (Int.negSucc 999999999999999998999999999999999989999999999999999999) (Int.ofNat 1) rfl
       have q1430 := Oom.fuse_both _ _ _ _ _ _ q1429 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
       have q1431 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999998999999999999999989999999999999999999999999999999999996) (Int.ofNat 1)
       have q1432 := @Eq.refl ℤ (Int.negSucc 999999999999999998999999999999999989999999999999999999999999999999999996000000000000000003999999999999999999999999999999999999999999999999999999)
       have q1433 := Oom.fuse_both _ _ _ _ _ _ q1431 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.negSucc 999999999999999998999999999999999989999999999999999999999999999999999996000000000000000003999999999999999999999999999999999999999999999999999999) q1432
       have q1434 := Oom.fuse_left _ _ _ _ _ _ q1433 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1435 := Oom.fuse_cancel _ _ _ _ _ _ q1434 q45 (Int.negSucc 999999999999999998999999999999999989999999999999999999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1436 := Oom.fuse_both _ _ _ _ _ _ q1435 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
       have q1437 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 40)
       have q1438 := Oom.fuse_left _ _ _ _ _ _ q1437 q3 (Int.negSucc 999999999999999998999999999999999989999999999999999999999999999999999996000000000000000003999999999999999999999999999999999999999999999999999999)
         (Int.negSucc 24999999999999999974999999999999999749999999999999999999999999999999999900000000000000000099999999999999999999999999999999999999999999999999999) rfl
       have q1439 := Oom.fuse_cancel _ _ _ _ _ _ q1438 q31 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1440 := Oom.fuse_both _ _ _ _ _ _ q1439 Oom.dotU (Int.negSucc 60) (Int.negSucc 58) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 119))
       have q1441 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 24999999999999999974999999999999999749999999999999999999999999999999999900000000000000000100000000000000000000000000000000000000000000000000000)
         (Int.ofNat 24999999999999999974999999999999999749999999999999999999999999999999999900000000000000000100000000000000000000000000000000000000000000000000000000000000000000003)
       have q1442 := Oom.fuse_cancel _ _ _ _ _ _ q1441 q3 (Int.negSucc 24999999999999999974999999999999999749999999999999999999999999999999999900000000000000000099999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
         (@Eq.refl ℤ (Int.ofNat 0))
       have q1443 := @Eq.refl ℤ (Int.negSucc 24999999999999999974999999999999999749999999999999999999999999999999999900000000000000000100000000000000000000000000000000000000000000000000000000000000000000002)
       have q1444 := Oom.fuse_both _ _ _ _ _ _ q1442 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1443
       have q1445 := Oom.fuse_pos _ _ _ _ _ _ q1444 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q388
       have q1446 := Oom.fuse_pos _ _ _ _ _ _ q1440 rfl rfl rfl true _ q1445 q994
       have q1447 := Oom.fuse_pos _ _ _ _ _ _ q1436 rfl rfl rfl true _ q1446 q394
       have q1448 := Oom.fuse_pos _ _ _ _ _ _ q1430 rfl rfl rfl true _ q1447 q396
       have q1449 := Oom.fuse_pos _ _ _ _ _ _ q1422 rfl rfl rfl true _ q1448 q412
       have q1450 := Oom.fuse_pos _ _ _ _ _ _ q1415 rfl rfl rfl true _ q1449 q428
       have q1451 := Oom.fuse_pos _ _ _ _ _ _ q1408 rfl rfl rfl true _ q1450 q444
       have q1452 := Oom.fuse_cancel _ _ _ _ _ _ q1399 (Oom.L n) (Int.negSucc 19) (Int.ofNat 1) rfl
       have q1453 := Oom.fuse_both _ _ _ _ _ _ q1452 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) (@Eq.refl ℤ (Int.negSucc 60))
       have q1454 := Oom.fuse_pos _ _ _ _ _ _ q1453 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1451 q1216
       have q1455 := Oom.fuse_pos _ _ _ _ _ _ q1402 rfl rfl rfl true _ q1454 q1232
       have q1456 := Oom.fuse_pos _ _ _ _ _ _ q1394 rfl rfl rfl true _ q1455 q552
       have q1457 := Oom.fuse_cancel _ _ _ _ _ _ q934 q936 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1458 := Oom.fuse_both _ _ _ _ _ _ q1457 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
       have q1459 := Oom.fuse_neg _ _ _ _ _ _ q1458 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1456
       have q1460 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q945 q1386 q1459)
       have q1461 := Oom.fuse_cancel _ _ _ _ _ _ q928 q936 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1462 := Oom.fuse_both _ _ _ _ _ _ q1461 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1463 := Oom.fuse_pos _ _ _ _ _ _ q1462 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1460
       have q1464 := Oom.fuse_neg _ _ _ _ _ _ q939 rfl rfl rfl false false q1463
       have q1465 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q899 (Oom.dot (Int.ofNat 1) q936 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1464
       have q1466 := Oom.fuse_pos _ _ _ _ _ _ q930 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1465)
       have q1467 := Oom.Laws.L_leRow _ _ (Oom.eq_le q752 _ (@Eq.refl ℕ (q751 * strip c)))
       have q1468 := Oom.fuse_right _ _ _ _ _ _ q19 q230 (Int.ofNat 2) (Int.negSucc 1) rfl
       have q1469 := Oom.fuse_right _ _ _ _ _ _ q1468 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1470 := Oom.fuse_right _ _ _ _ _ _ q1469 q209 (Int.negSucc 12) (Int.ofNat 13) rfl
       let q1471 := Oom.L (q751 * strip c)
       have q1472 := Oom.fuse_left _ _ _ _ _ _ q1470 q1471 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q1473 := Oom.fuse_cancel _ _ _ _ _ _ q1472 q898 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1474 := Oom.fuse_both _ _ _ _ _ _ q1473 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1475 := Oom.fuse_cancel _ _ _ _ _ _ q25 q230 (Int.negSucc 1) (Int.ofNat 2) rfl
       have q1476 := Oom.fuse_cancel _ _ _ _ _ _ q1475 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1477 := Oom.fuse_cancel _ _ _ _ _ _ q1476 q209 (Int.ofNat 13) (Int.negSucc 12) rfl
       have q1478 := Oom.fuse_cancel _ _ _ _ _ _ q1477 q1471 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1479 := Oom.fuse_both _ _ _ _ _ _ q1478 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       let q1481 := Oom.L (strip c)
       let q1482 := Oom.L q751
       have q1484 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q751 * strip c))
       have q1486 := fun (q1480 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1471 (Oom.dot (Int.ofNat 1) q1481 (Oom.dot (Int.ofNat 1) q1482 Oom.dotZ))))) (q1483 : Oom.Miss false (Oom.dot
         (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1471 Oom.dotZ))) => And.left q1484 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1471 _ _ _ (@Oom.Order.step _ _ q1482 q1481 _ _ rfl) rfl) q1480) q1483
       have q1487 := Oom.fuse_left _ _ _ _ _ _ q1470 q1482 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1488 := Oom.fuse_left _ _ _ _ _ _ q1487 q1481 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q1489 := Oom.fuse_cancel _ _ _ _ _ _ q1488 q1471 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1490 := Oom.fuse_both _ _ _ _ _ _ q1489 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1491 := Oom.fuse_left _ _ _ _ _ _ q1475 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1492 := Oom.fuse_cancel _ _ _ _ _ _ q1491 q209 (Int.ofNat 13) (Int.negSucc 12) rfl
       have q1493 := Oom.fuse_left _ _ _ _ _ _ q1492 q1482 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
       have q1494 := Oom.fuse_cancel _ _ _ _ _ _ q1493 q1481 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1495 := Oom.fuse_both _ _ _ _ _ _ q1494 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1496 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q751))
       have q1497 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1498 := Oom.fuse_both _ _ _ _ _ _ q1497 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1499 := Oom.fuse_pos _ _ _ _ _ _ q1498 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
       let q1500 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1482 (Oom.dot (Int.ofNat 1) (Oom.L n) Oom.dotZ))
       have q1501 := Oom.FM.Forward.constImp (Oom.Miss false q1500) _ q1499
       have q1502 := Oom.FM.Forward.lift2 (Oom.Miss false q1500) _ _ (And.right q1496) (@Oom.FM.Forward.trivialImp _) q1501
       have q1503 := Oom.fuse_cancel _ _ _ _ _ _ q25 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1504 := Oom.fuse_cancel _ _ _ _ _ _ q1503 q1482 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1505 := Oom.fuse_both _ _ _ _ _ _ q1504 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1506 := Oom.fuse_pos _ _ _ _ _ _ q1505 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1502)
       have q1507 := Oom.fuse_right _ _ _ _ _ _ q1468 q209 (Int.negSucc 12) (Int.ofNat 13) rfl
       let q1508 := Oom.L (c.T ^ 2 / c.p ^ 13)
       have q1509 := Oom.fuse_left _ _ _ _ _ _ q1507 q1508 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1510 := Oom.fuse_cancel _ _ _ _ _ _ q1509 q1481 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1511 := Oom.fuse_both _ _ _ _ _ _ q1510 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       let q1513 := Oom.L (c.p ^ 13)
       let q1514 := Oom.L (c.T ^ 2)
       have q1517 := fun (q1512 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1508 (Oom.dot (Int.negSucc 0) q1513 (Oom.dot (Int.ofNat 1) q1514 Oom.dotZ))))) (q1515 : Oom.Miss false (Oom.dot
         (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1508 Oom.dotZ))) => And.left (@Oom.Laws.L_div_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1508 _ _ _ (@Oom.Order.step _ _ q1514 q1513 _ _ rfl) rfl) q1512) q1515
       have q1518 := Oom.fuse_left _ _ _ _ _ _ q1507 q1514 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1519 := Oom.fuse_left _ _ _ _ _ _ q1518 q1513 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1520 := Oom.fuse_cancel _ _ _ _ _ _ q1519 q1508 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1521 := Oom.fuse_both _ _ _ _ _ _ q1520 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1522 := Oom.fuse_left _ _ _ _ _ _ q25 q230 (Int.negSucc 1) (Int.negSucc 1) rfl
       have q1523 := Oom.fuse_cancel _ _ _ _ _ _ q1522 q209 (Int.ofNat 13) (Int.negSucc 12) rfl
       have q1524 := Oom.fuse_left _ _ _ _ _ _ q1523 q1514 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1525 := Oom.fuse_cancel _ _ _ _ _ _ q1524 q1513 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1526 := Oom.fuse_both _ _ _ _ _ _ q1525 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1527 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.T ^ 2)) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
       have q1528 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
       have q1529 := Oom.fuse_right _ _ _ _ _ _ q1528 q230 (Int.ofNat 2) (Int.negSucc 0) rfl
       have q1530 := Oom.fuse_left _ _ _ _ _ _ q1529 q304 (Int.ofNat 2) (Int.ofNat 1) rfl
       have q1531 := Oom.fuse_cancel _ _ _ _ _ _ q1530 q1514 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1532 := Oom.fuse_both _ _ _ _ _ _ q1531 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1533 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
       have q1534 := Oom.fuse_right _ _ _ _ _ _ q19 q230 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1535 := Oom.fuse_left _ _ _ _ _ _ q1534 q635 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1536 := Oom.fuse_cancel _ _ _ _ _ _ q1535 q304 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1537 := Oom.fuse_both _ _ _ _ _ _ q1536 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1538 := Oom.fuse_cancel _ _ _ _ _ _ q25 q230 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1539 := Oom.fuse_cancel _ _ _ _ _ _ q1538 q635 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1540 := Oom.fuse_both _ _ _ _ _ _ q1539 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1541 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q635 (Oom.dot (Int.ofNat 1) q230 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dT)))
       have q1542 := Oom.fuse_pos _ _ _ _ _ _ q1540 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1541
       have q1543 := Oom.fuse_neg _ _ _ _ _ _ q1537 rfl rfl rfl false false q1542
       have q1544 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q304 (Oom.dot (Int.ofNat 1) q635 Oom.dotZ)))) _ q1533 q1543
       have q1545 := Oom.fuse_cancel _ _ _ _ _ _ q1538 q304 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1546 := Oom.fuse_both _ _ _ _ _ _ q1545 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1547 := Oom.fuse_pos _ _ _ _ _ _ q1546 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1544)
       have q1548 := Oom.fuse_neg _ _ _ _ _ _ q1532 rfl rfl rfl false false q1547
       have q1549 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
       have q1550 := Oom.fuse_right _ _ _ _ _ _ q1549 q370 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999) rfl
       have q1551 := Oom.fuse_cancel _ _ _ _ _ _ q1550 q230 (Int.negSucc 1) (Int.ofNat 1) rfl
       have q1552 := Oom.fuse_both _ _ _ _ _ _ q1551 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1553 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000) (Int.ofNat 1)
       have q1554 := Oom.fuse_right _ _ _ _ _ _ q1553 q147 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999999999999999999999) rfl
       have q1555 := Oom.fuse_cancel _ _ _ _ _ _ q1554 q370 (Int.negSucc 1999999999999999999) (Int.ofNat 1) rfl
       have q1556 := Oom.fuse_both _ _ _ _ _ _ q1555 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1557 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000) (Int.ofNat 1)
       have q1558 := Oom.fuse_right _ _ _ _ _ _ q1557 q45 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999999999999999999999999999999999999999) rfl
       have q1559 := Oom.fuse_cancel _ _ _ _ _ _ q1558 q147 (Int.negSucc 1999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1560 := Oom.fuse_both _ _ _ _ _ _ q1559 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1561 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
       have q1562 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       have q1563 := Oom.fuse_right _ _ _ _ _ _ q1561 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q1562
       have q1564 := Oom.fuse_cancel _ _ _ _ _ _ q1563 q45 (Int.negSucc 1999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1565 := Oom.fuse_both _ _ _ _ _ _ q1564 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1566 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
         (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q1567 := Oom.fuse_cancel _ _ _ _ _ _ q1566 q3 (Int.negSucc 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1568 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q1569 := Oom.fuse_both _ _ _ _ _ _ q1567 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1568
       have q1570 := Oom.fuse_pos _ _ _ _ _ _ q1569 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q388
       have q1571 := Oom.fuse_pos _ _ _ _ _ _ q1565 rfl rfl rfl true _ q1570 q394
       have q1572 := Oom.fuse_pos _ _ _ _ _ _ q1560 rfl rfl rfl true _ q1571 q396
       have q1573 := Oom.fuse_pos _ _ _ _ _ _ q1556 rfl rfl rfl true _ q1572 q412
       have q1574 := Oom.fuse_pos _ _ _ _ _ _ q1552 rfl rfl rfl true _ q1573 q428
       have q1575 := Oom.fuse_cancel _ _ _ _ _ _ q1468 q1514 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1576 := Oom.fuse_both _ _ _ _ _ _ q1575 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
       have q1577 := Oom.fuse_neg _ _ _ _ _ _ q1576 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1574
       have q1578 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1514 (Oom.dot (Int.ofNat 2) q304 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
         (Int.negSucc 0) q1514 Oom.dotZ))) _ q1527 q1548 q1577
       have q1579 := Oom.fuse_cancel _ _ _ _ _ _ q1475 q1514 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1580 := Oom.fuse_both _ _ _ _ _ _ q1579 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1581 := Oom.fuse_pos _ _ _ _ _ _ q1580 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1578)
       have q1582 := Oom.fuse_pos _ _ _ _ _ _ q1526 rfl rfl rfl true _ q1581 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powRow_lo _ _ _ rfl 13 rfl (@Eq.refl Bool true)))
       have q1583 := Oom.fuse_neg _ _ _ _ _ _ q1521 rfl rfl rfl false false q1582
       have q1584 := Oom.fuse_right _ _ _ _ _ _ q198 q147 (Int.ofNat 1) (Int.ofNat 13) rfl
       have q1585 := Oom.fuse_left _ _ _ _ _ _ q1584 q230 (Int.negSucc 1) (Int.negSucc 1) rfl
       have q1586 := Oom.fuse_cancel _ _ _ _ _ _ q1585 q209 (Int.ofNat 13) (Int.negSucc 0) rfl
       have q1587 := Oom.fuse_both _ _ _ _ _ _ q1586 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1588 := Oom.fuse_left _ _ _ _ _ _ q1549 q147 (Int.ofNat 13) (Int.ofNat 13) rfl
       have q1589 := Oom.fuse_right _ _ _ _ _ _ q1588 q370 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999) rfl
       have q1590 := Oom.fuse_cancel _ _ _ _ _ _ q1589 q230 (Int.negSucc 1) (Int.ofNat 1) rfl
       have q1591 := Oom.fuse_both _ _ _ _ _ _ q1590 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1592 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999999999999999999999999999999999987) (Int.ofNat 1)
       have q1593 := Oom.fuse_right _ _ _ _ _ _ q1592 q45 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999999999999999999986999999999999999999) rfl
       have q1594 := Oom.fuse_cancel _ _ _ _ _ _ q1593 q147 (Int.negSucc 1999999999999999999999999999999999986) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1595 := Oom.fuse_both _ _ _ _ _ _ q1594 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1596 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999999999999999999999999999999999987000000000000000000) (Int.ofNat 1)
       have q1597 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999986999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
       have q1598 := Oom.fuse_right _ _ _ _ _ _ q1596 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.negSucc 1999999999999999999999999999999999986999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q1597
       have q1599 := Oom.fuse_cancel _ _ _ _ _ _ q1598 q45 (Int.negSucc 1999999999999999999999999999999999986999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1600 := Oom.fuse_both _ _ _ _ _ _ q1599 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1601 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999999999999999999999999999999999987000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
         (Int.ofNat 1999999999999999999999999999999999987000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
       have q1602 := Oom.fuse_cancel _ _ _ _ _ _ q1601 q3 (Int.negSucc 1999999999999999999999999999999999986999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1603 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999987000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
       have q1604 := Oom.fuse_both _ _ _ _ _ _ q1602 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1603
       have q1605 := Oom.fuse_pos _ _ _ _ _ _ q1604 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q388
       have q1606 := Oom.fuse_pos _ _ _ _ _ _ q1600 rfl rfl rfl true _ q1605 q394
       have q1607 := Oom.fuse_pos _ _ _ _ _ _ q1595 rfl rfl rfl true _ q1606 q396
       have q1608 := Oom.fuse_both _ _ _ _ _ _ q1553 q147 (Int.ofNat 13) (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999999999999999999986) rfl
       have q1609 := Oom.fuse_cancel _ _ _ _ _ _ q1608 q370 (Int.negSucc 1999999999999999999) (Int.ofNat 1) rfl
       have q1610 := Oom.fuse_both _ _ _ _ _ _ q1609 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1611 := Oom.fuse_pos _ _ _ _ _ _ q1610 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1607 q412
       have q1612 := Oom.fuse_pos _ _ _ _ _ _ q1591 rfl rfl rfl true _ q1611 q428
       have q1613 := Oom.fuse_pos _ _ _ _ _ _ q1587 rfl rfl rfl true _ q1612 (Oom.FM.Forward.toHolds _ _ q885)
       have q1614 := Oom.fuse_cancel _ _ _ _ _ _ q1507 q1508 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1615 := Oom.fuse_both _ _ _ _ _ _ q1614 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1616 := Oom.fuse_neg _ _ _ _ _ _ q1615 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1613
       have q1617 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1517 q1583 q1616)
       have q1618 := Oom.fuse_cancel _ _ _ _ _ _ q1475 q209 (Int.ofNat 13) (Int.negSucc 12) rfl
       have q1619 := Oom.fuse_cancel _ _ _ _ _ _ q1618 q1508 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1620 := Oom.fuse_both _ _ _ _ _ _ q1619 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1621 := Oom.fuse_pos _ _ _ _ _ _ q1620 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1617
       have q1622 := Oom.fuse_neg _ _ _ _ _ _ q1511 rfl rfl rfl false false q1621
       have q1623 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1481 (Oom.dot (Int.ofNat 1) q1508 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1622
       have q1624 := Oom.fuse_pos _ _ _ _ _ _ q1495 rfl rfl rfl true _ q1506 (Oom.FM.Forward.toHolds _ _ q1623)
       have q1625 := Oom.fuse_neg _ _ _ _ _ _ q1490 rfl rfl rfl false false q1624
       have q1626 := Oom.fuse_left _ _ _ _ _ _ q25 q147 (Int.ofNat 13) (Int.ofNat 13) rfl
       have q1627 := Oom.fuse_left _ _ _ _ _ _ q1626 q230 (Int.negSucc 1) (Int.negSucc 1) rfl
       have q1628 := Oom.fuse_cancel _ _ _ _ _ _ q1627 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1629 := Oom.fuse_both _ _ _ _ _ _ q1628 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1630 := Oom.fuse_pos _ _ _ _ _ _ q1629 rfl rfl rfl true _ q1612 q1216
       have q1631 := Oom.fuse_left _ _ _ _ _ _ q1585 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1632 := Oom.fuse_cancel _ _ _ _ _ _ q1631 q209 (Int.ofNat 13) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1633 := Oom.fuse_both _ _ _ _ _ _ q1632 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1634 := Oom.fuse_pos _ _ _ _ _ _ q1633 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1630 (Oom.FM.Forward.toHolds _ _ q885)
       have q1635 := Oom.fuse_cancel _ _ _ _ _ _ q1470 q1471 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1636 := Oom.fuse_both _ _ _ _ _ _ q1635 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1637 := Oom.fuse_neg _ _ _ _ _ _ q1636 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1634
       have q1638 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1486 q1625 q1637)
       have q1639 := Oom.fuse_pos _ _ _ _ _ _ q1479 rfl rfl rfl true _ Oom.miss_zero q1638
       have q1640 := Oom.fuse_neg _ _ _ _ _ _ q1474 rfl rfl rfl false false q1639
       have q1641 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q898 (Oom.dot (Int.ofNat 1) q1471 Oom.dotZ)))) _ q1467 q1640
       have q1642 := Oom.fuse_pos _ _ _ _ _ _ q923 rfl rfl rfl true _ q1466 (Oom.FM.Forward.toHolds _ _ q1641)
       have q1643 := Oom.fuse_neg _ _ _ _ _ _ q912 rfl rfl rfl false false q1642
       have q1644 := Oom.fuse_left _ _ _ _ _ _ q1389 q230 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1645 := Oom.fuse_left _ _ _ _ _ _ q1644 q229 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1646 := Oom.fuse_left _ _ _ _ _ _ q1645 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1647 := Oom.fuse_left _ _ _ _ _ _ q1646 q209 (Int.negSucc 6) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
       have q1648 := Oom.fuse_cancel _ _ _ _ _ _ q1647 q228 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1649 := Oom.fuse_both _ _ _ _ _ _ q1648 Oom.dotU (Int.negSucc 1) (Int.negSucc 58) (Int.negSucc 60) rfl
       have q1650 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 7) (Int.ofNat 1)
       have q1651 := Oom.fuse_left _ _ _ _ _ _ q1650 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) rfl
       have q1652 := Oom.fuse_left _ _ _ _ _ _ q1651 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1653 := Oom.fuse_left _ _ _ _ _ _ q1652 q45 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
       have q1654 := Oom.fuse_left _ _ _ _ _ _ q1653 q370 (Int.ofNat 10) (Int.ofNat 10) rfl
       have q1655 := Oom.fuse_left _ _ _ _ _ _ q1654 q230 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1656 := Oom.fuse_left _ _ _ _ _ _ q1655 q229 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1657 := Oom.fuse_both _ _ _ _ _ _ q1656 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 7) rfl
       have q1658 := Oom.fuse_cancel _ _ _ _ _ _ q1657 q209 (Int.negSucc 6) (Int.ofNat 1) rfl
       have q1659 := Oom.fuse_both _ _ _ _ _ _ q1658 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
       have q1660 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 8) (Int.ofNat 1)
       have q1661 := Oom.fuse_left _ _ _ _ _ _ q1660 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) rfl
       have q1662 := Oom.fuse_left _ _ _ _ _ _ q1661 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1663 := Oom.fuse_left _ _ _ _ _ _ q1662 q45 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
       have q1664 := Oom.fuse_left _ _ _ _ _ _ q1663 q370 (Int.ofNat 10) (Int.ofNat 10) rfl
       have q1665 := Oom.fuse_left _ _ _ _ _ _ q1664 q230 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1666 := Oom.fuse_left _ _ _ _ _ _ q1665 q229 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1667 := Oom.fuse_cancel _ _ _ _ _ _ q1666 (Oom.L n) (Int.negSucc 7) (Int.ofNat 1) rfl
       have q1668 := Oom.fuse_both _ _ _ _ _ _ q1667 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
       have q1669 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
       have q1670 := Oom.fuse_left _ _ _ _ _ _ q1669 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) rfl
       have q1671 := Oom.fuse_left _ _ _ _ _ _ q1670 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1672 := Oom.fuse_left _ _ _ _ _ _ q1671 q45 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
       have q1673 := Oom.fuse_both _ _ _ _ _ _ q1672 q370 (Int.ofNat 10) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989) rfl
       have q1674 := Oom.fuse_cancel _ _ _ _ _ _ q1673 q230 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
       have q1675 := Oom.fuse_both _ _ _ _ _ _ q1674 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
       have q1676 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990) (Int.ofNat 1)
       have q1677 := Oom.fuse_left _ _ _ _ _ _ q1676 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) rfl
       have q1678 := Oom.fuse_left _ _ _ _ _ _ q1677 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1679 := Oom.fuse_left _ _ _ _ _ _ q1678 q45 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
       have q1680 := Oom.fuse_right _ _ _ _ _ _ q1679 q147 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989999999999999999999) rfl
       have q1681 := Oom.fuse_cancel _ _ _ _ _ _ q1680 q370 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) rfl
       have q1682 := Oom.fuse_both _ _ _ _ _ _ q1681 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
       have q1683 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000000000) (Int.ofNat 1)
       have q1684 := Oom.fuse_left _ _ _ _ _ _ q1683 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) q1424
       have q1685 := Oom.fuse_left _ _ _ _ _ _ q1684 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1686 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999989999999999999999999999999999999999995)
       have q1687 := Oom.fuse_both _ _ _ _ _ _ q1685 q45 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999989999999999999999999999999999999999995) q1686
       have q1688 := Oom.fuse_cancel _ _ _ _ _ _ q1687 q147 (Int.negSucc 1000000000000000000999999999999999989999999999999999999) (Int.ofNat 1) rfl
       have q1689 := Oom.fuse_both _ _ _ _ _ _ q1688 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
       have q1690 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999989999999999999999999999999999999999996) (Int.ofNat 1)
       have q1691 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999989999999999999999999999999999999999996000000000000000003999999999999999999999999999999999999999999999999999999)
       have q1692 := Oom.fuse_both _ _ _ _ _ _ q1690 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.negSucc 1000000000000000000999999999999999989999999999999999999999999999999999996000000000000000003999999999999999999999999999999999999999999999999999999) q1691
       have q1693 := Oom.fuse_left _ _ _ _ _ _ q1692 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1694 := Oom.fuse_cancel _ _ _ _ _ _ q1693 q45 (Int.negSucc 1000000000000000000999999999999999989999999999999999999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1695 := Oom.fuse_both _ _ _ _ _ _ q1694 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
       have q1696 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 25000000000000000024999999999999999749999999999999999999999999999999999900000000000000000100000000000000000000000000000000000000000000000000000)
         (Int.ofNat 25000000000000000024999999999999999749999999999999999999999999999999999900000000000000000100000000000000000000000000000000000000000000000000000000000000000000003)
       have q1697 := Oom.fuse_cancel _ _ _ _ _ _ q1696 q3 (Int.negSucc 25000000000000000024999999999999999749999999999999999999999999999999999900000000000000000099999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
         (@Eq.refl ℤ (Int.ofNat 0))
       have q1698 := @Eq.refl ℤ (Int.negSucc 25000000000000000024999999999999999749999999999999999999999999999999999900000000000000000100000000000000000000000000000000000000000000000000000000000000000000002)
       have q1699 := Oom.fuse_both _ _ _ _ _ _ q1697 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1698
       have q1700 := Oom.fuse_pos _ _ _ _ _ _ q1699 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q388
       have q1701 := Oom.fuse_left _ _ _ _ _ _ q1437 q3 (Int.negSucc 1000000000000000000999999999999999989999999999999999999999999999999999996000000000000000003999999999999999999999999999999999999999999999999999999)
         (Int.negSucc 25000000000000000024999999999999999749999999999999999999999999999999999900000000000000000099999999999999999999999999999999999999999999999999999) rfl
       have q1702 := Oom.fuse_cancel _ _ _ _ _ _ q1701 q31 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1703 := Oom.fuse_both _ _ _ _ _ _ q1702 Oom.dotU (Int.negSucc 60) (Int.negSucc 58) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 119))
       have q1704 := Oom.fuse_pos _ _ _ _ _ _ q1703 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1700 q994
       have q1705 := Oom.fuse_pos _ _ _ _ _ _ q1695 rfl rfl rfl true _ q1704 q394
       have q1706 := Oom.fuse_pos _ _ _ _ _ _ q1689 rfl rfl rfl true _ q1705 q396
       have q1707 := Oom.fuse_pos _ _ _ _ _ _ q1682 rfl rfl rfl true _ q1706 q412
       have q1708 := Oom.fuse_pos _ _ _ _ _ _ q1675 rfl rfl rfl true _ q1707 q428
       have q1709 := Oom.fuse_both _ _ _ _ _ _ q1405 q230 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
       have q1710 := Oom.fuse_cancel _ _ _ _ _ _ q1709 q229 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1711 := Oom.fuse_both _ _ _ _ _ _ q1710 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) (@Eq.refl ℤ (Int.negSucc 60))
       have q1712 := Oom.fuse_pos _ _ _ _ _ _ q1711 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1708 q444
       have q1713 := Oom.fuse_pos _ _ _ _ _ _ q1668 rfl rfl rfl true _ q1712 q1216
       have q1714 := Oom.fuse_pos _ _ _ _ _ _ q1659 rfl rfl rfl true _ q1713 q1232
       have q1715 := Oom.fuse_pos _ _ _ _ _ _ q1649 rfl rfl rfl true _ q1714 q552
       have q1716 := Oom.fuse_cancel _ _ _ _ _ _ q908 q768 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1717 := Oom.fuse_both _ _ _ _ _ _ q1716 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
       have q1718 := Oom.fuse_neg _ _ _ _ _ _ q1717 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1715
       have q1719 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q902 q1643 q1718)
       have q1720 := Oom.fuse_pos _ _ _ _ _ _ q783 rfl rfl rfl true _ q896 q1719
       have q1721 := Oom.fuse_neg _ _ _ _ _ _ q774 rfl rfl rfl false false q1720
       have q1722 := Oom.fuse_left _ _ _ _ _ _ q1388 q230 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1723 := Oom.fuse_left _ _ _ _ _ _ q1722 q229 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1724 := Oom.fuse_left _ _ _ _ _ _ q1723 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1725 := Oom.fuse_left _ _ _ _ _ _ q1724 q209 (Int.ofNat 13) (Int.ofNat 13) (@Eq.refl ℤ (Int.ofNat 13))
       have q1726 := Oom.fuse_cancel _ _ _ _ _ _ q1725 q228 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1727 := Oom.fuse_both _ _ _ _ _ _ q1726 Oom.dotU (Int.negSucc 1) (Int.negSucc 58) (Int.negSucc 60) rfl
       have q1728 := Oom.fuse_left _ _ _ _ _ _ q198 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) rfl
       have q1729 := Oom.fuse_left _ _ _ _ _ _ q1728 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1730 := Oom.fuse_left _ _ _ _ _ _ q1729 q45 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
       have q1731 := Oom.fuse_right _ _ _ _ _ _ q1730 q147 (Int.ofNat 1) (Int.ofNat 13) (@Eq.refl ℤ (Int.ofNat 13))
       have q1732 := Oom.fuse_left _ _ _ _ _ _ q1731 q230 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1733 := Oom.fuse_left _ _ _ _ _ _ q1732 q229 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1734 := Oom.fuse_left _ _ _ _ _ _ q1733 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1735 := Oom.fuse_cancel _ _ _ _ _ _ q1734 q209 (Int.ofNat 13) (Int.negSucc 0) rfl
       have q1736 := Oom.fuse_both _ _ _ _ _ _ q1735 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
       have q1737 := Oom.fuse_left _ _ _ _ _ _ q1404 q147 (Int.ofNat 13) (Int.ofNat 13) rfl
       have q1738 := Oom.fuse_left _ _ _ _ _ _ q1737 q230 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1739 := Oom.fuse_left _ _ _ _ _ _ q1738 q229 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1740 := Oom.fuse_cancel _ _ _ _ _ _ q1739 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1741 := Oom.fuse_both _ _ _ _ _ _ q1740 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
       have q1742 := Oom.fuse_left _ _ _ _ _ _ q1672 q147 (Int.ofNat 13) (Int.ofNat 13) rfl
       have q1743 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999999)
       have q1744 := Oom.fuse_right _ _ _ _ _ _ q1742 q370 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999) q1743
       have q1745 := Oom.fuse_cancel _ _ _ _ _ _ q1744 q230 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1746 := Oom.fuse_both _ _ _ _ _ _ q1745 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) (@Eq.refl ℤ (Int.negSucc 60))
       have q1747 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000) (Int.ofNat 1)
       have q1748 := Oom.fuse_left _ _ _ _ _ _ q1747 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) rfl
       have q1749 := Oom.fuse_left _ _ _ _ _ _ q1748 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1750 := Oom.fuse_left _ _ _ _ _ _ q1749 q45 (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
       have q1751 := Oom.fuse_both _ _ _ _ _ _ q1750 q147 (Int.ofNat 13) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999999999999999999986) rfl
       have q1752 := Oom.fuse_cancel _ _ _ _ _ _ q1751 q370 (Int.negSucc 1000000000000000000999999999999999999) (Int.ofNat 1) rfl
       have q1753 := Oom.fuse_both _ _ _ _ _ _ q1752 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
       have q1754 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999999999999999999999987) (Int.ofNat 1)
       have q1755 := Oom.fuse_left _ _ _ _ _ _ q1754 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999) q1424
       have q1756 := Oom.fuse_left _ _ _ _ _ _ q1755 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1757 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999999999999999999999986999999999999999995)
       have q1758 := Oom.fuse_both _ _ _ _ _ _ q1756 q45 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000999999999999999999999999999999999986999999999999999995) q1757
       have q1759 := Oom.fuse_cancel _ _ _ _ _ _ q1758 q147 (Int.negSucc 1000000000000000000999999999999999999999999999999999986) (Int.ofNat 1) rfl
       have q1760 := Oom.fuse_both _ _ _ _ _ _ q1759 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
       have q1761 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999999999999999999999986999999999999999996) (Int.ofNat 1)
       have q1762 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999999999999999999999986999999999999999996000000000000000003999999999999999999999999999999999999999999999999999999)
       have q1763 := Oom.fuse_both _ _ _ _ _ _ q1761 q3 (Int.negSucc 3999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
         (Int.negSucc 1000000000000000000999999999999999999999999999999999986999999999999999996000000000000000003999999999999999999999999999999999999999999999999999999) q1762
       have q1764 := Oom.fuse_left _ _ _ _ _ _ q1763 q31 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
       have q1765 := Oom.fuse_cancel _ _ _ _ _ _ q1764 q45 (Int.negSucc 1000000000000000000999999999999999999999999999999999986999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1766 := Oom.fuse_both _ _ _ _ _ _ q1765 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) rfl
       have q1767 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 25000000000000000024999999999999999999999999999999999674999999999999999900000000000000000100000000000000000000000000000000000000000000000000000)
         (Int.ofNat 25000000000000000024999999999999999999999999999999999674999999999999999900000000000000000100000000000000000000000000000000000000000000000000000000000000000000003)
       have q1768 := Oom.fuse_cancel _ _ _ _ _ _ q1767 q3 (Int.negSucc 25000000000000000024999999999999999999999999999999999674999999999999999900000000000000000099999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
         (@Eq.refl ℤ (Int.ofNat 0))
       have q1769 := @Eq.refl ℤ (Int.negSucc 25000000000000000024999999999999999999999999999999999674999999999999999900000000000000000100000000000000000000000000000000000000000000000000000000000000000000002)
       have q1770 := Oom.fuse_both _ _ _ _ _ _ q1768 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1769
       have q1771 := Oom.fuse_pos _ _ _ _ _ _ q1770 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q388
       have q1772 := Oom.fuse_left _ _ _ _ _ _ q1437 q3 (Int.negSucc 1000000000000000000999999999999999999999999999999999986999999999999999996000000000000000003999999999999999999999999999999999999999999999999999999)
         (Int.negSucc 25000000000000000024999999999999999999999999999999999674999999999999999900000000000000000099999999999999999999999999999999999999999999999999999) rfl
       have q1773 := Oom.fuse_cancel _ _ _ _ _ _ q1772 q31 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1774 := Oom.fuse_both _ _ _ _ _ _ q1773 Oom.dotU (Int.negSucc 60) (Int.negSucc 58) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 119))
       have q1775 := Oom.fuse_pos _ _ _ _ _ _ q1774 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1771 q994
       have q1776 := Oom.fuse_pos _ _ _ _ _ _ q1766 rfl rfl rfl true _ q1775 q394
       have q1777 := Oom.fuse_pos _ _ _ _ _ _ q1760 rfl rfl rfl true _ q1776 q396
       have q1778 := Oom.fuse_pos _ _ _ _ _ _ q1753 rfl rfl rfl true _ q1777 q412
       have q1779 := Oom.fuse_pos _ _ _ _ _ _ q1746 rfl rfl rfl true _ q1778 q428
       have q1780 := Oom.fuse_both _ _ _ _ _ _ q1737 q230 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
       have q1781 := Oom.fuse_cancel _ _ _ _ _ _ q1780 q229 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
       have q1782 := Oom.fuse_both _ _ _ _ _ _ q1781 Oom.dotU (Int.negSucc 60) (Int.ofNat 0) (Int.negSucc 60) (@Eq.refl ℤ (Int.negSucc 60))
       have q1783 := Oom.fuse_pos _ _ _ _ _ _ q1782 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1779 q444
       have q1784 := Oom.fuse_pos _ _ _ _ _ _ q1741 rfl rfl rfl true _ q1783 q1216
       have q1785 := Oom.fuse_pos _ _ _ _ _ _ q1736 rfl rfl rfl true _ q1784 (Oom.FM.Forward.toHolds _ _ q885)
       have q1786 := Oom.fuse_pos _ _ _ _ _ _ q1727 rfl rfl rfl true _ q1785 q552
       have q1787 := Oom.fuse_cancel _ _ _ _ _ _ q750 q755 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1788 := Oom.fuse_both _ _ _ _ _ _ q1787 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
       have q1789 := Oom.fuse_neg _ _ _ _ _ _ q1788 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1786
       have q1790 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q755 (Oom.dot (Int.ofNat 1) q768 (Oom.dot (Int.ofNat 1) q769 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
         (Oom.dot (Int.negSucc 0) q755 Oom.dotZ))) _ q770 q1721 q1789
       have q1791 := Oom.fuse_pos _ _ _ _ _ _ q767 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1790)
       have q1792 := Oom.fuse_neg _ _ _ _ _ _ q758 rfl rfl rfl false false q1791
       have q1793 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q227 (Oom.dot (Int.ofNat 1) q755 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Tape.fee_le c _ _ _
         (@Sound.before c s t v _ n _ hv))) q1792
       let q1797 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q209 (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ))
       have q1803 := Oom.fuse_left _ _ _ _ _ _ q25 q147 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1804 := Oom.fuse_right _ _ _ _ _ _ q1803 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1805 := Oom.fuse_cancel _ _ _ _ _ _ q1804 q209 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1806 := Oom.fuse_both _ _ _ _ _ _ q1805 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1809 := fun (q1796 : Oom.Miss false q1797 → False) (q1798 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q209 (Oom.dot (Int.ofNat 1) q147 Oom.dotZ))) → False) (q1799 : Oom.Miss false (Oom.dot
         (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L n) (Oom.dot (Int.ofNat 1) q147 Oom.dotZ)))) => have q1801 := (fun (q1800 : Oom.Miss false q1797) => q1796 q1800 :); have q1808 := (fun (q1802 : Oom.Holds false q1797) =>
         have q1807 := (Oom.fuse_pos _ _ _ _ _ _ q1806 rfl rfl rfl false _ q1799 q1802 :); (q1798 q1807 :) :); (Oom.pivot _ _ q1801 q1808 :)
       have q1810 := Oom.combine _ _ _ q1809 (Oom.FM.Forward.lift1 _ _ q1220 q1231) q885
       have q1813 := Oom.fuse_right _ _ _ _ _ _ q19 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
       let q1814 := Oom.L (2 ^ c.M)
       have q1815 := Oom.fuse_left _ _ _ _ _ _ q1813 q1814 (Int.ofNat 1) (Int.ofNat 1) rfl
       have q1816 := Oom.fuse_cancel _ _ _ _ _ _ q1815 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
       have q1817 := Oom.fuse_both _ _ _ _ _ _ q1816 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
       have q1818 := Oom.fuse_cancel _ _ _ _ _ _ q25 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
       have q1819 := Oom.fuse_cancel _ _ _ _ _ _ q1818 q1814 (Int.ofNat 1) (Int.negSucc 0) rfl
       have q1820 := Oom.fuse_both _ _ _ _ _ _ q1819 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
       have q1821 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1814 (Oom.dot (Int.ofNat 1) q3 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M)))
       have q1822 := Oom.fuse_pos _ _ _ _ _ _ q1820 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1821
       have q1823 := Oom.fuse_neg _ _ _ _ _ _ q1817 rfl rfl rfl false false q1822
       have q1824 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q31 (Oom.dot (Int.ofNat 1) q1814 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q1823
       have q1826 := fun (q1 : Nat.lt c.E (Nat.clog 2 (Nat.card v.Secret))) => have q283 := (fun (q281 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q251 (Oom.dot (Int.negSucc 0) (Oom.L c.E) Oom.dotZ)))) => And.left
         (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q251 _ _ rfl) q281) :); have q743 := (Oom.combine _ _ _ q267 q280 (Oom.FM.Forward.lift1 _ _ q283 q742) :); have q1794 := (Oom.combine _ _ _ q222 q225
         (Oom.combine _ _ _ q249 q743 q1793) :); have q1795 := (Oom.combine _ _ _ q207 (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp))) q1794 :); have q1811 := (Oom.combine _ _ _ q161 (Oom.FM.Forward.lift1 _ _ q165 q175)
         (Oom.combine _ _ _ q189 q1795 q1810) :); have q1812 := (Oom.combine _ _ _ q60 (Oom.FM.Forward.lift1 _ _ q64 q145) q1811 :); (Oom.combine _ _ _ q15 (Oom.FM.Forward.lift1 _ _ q18 q29) (Oom.combine _ _ _ q43 q1812 q1824) :)
       exact Nat.le_of_not_gt q1826)
    have hc : 2 * c.E ≤ 32 * c.r * c.E := by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := 32 * c.r * c.E
                                              have q3 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 * c.E))
                                              have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                              let q5 := Oom.V c.S
                                              have q6 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.negSucc 3) (Int.ofNat 4) rfl
                                              let q7 := Oom.V c.dp
                                              have q8 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                              let q9 := Oom.V c.dT
                                              have q10 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              let q11 := Oom.V c.h
                                              have q12 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              let q13 := Oom.L c.E
                                              have q14 := Oom.fuse_left _ _ _ _ _ _ q12 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q15 := Oom.fuse_left _ _ _ _ _ _ q14 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              let q16 := Oom.L (2 * c.E)
                                              have q17 := Oom.fuse_cancel _ _ _ _ _ _ q15 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                              have q20 := Oom.fuse_left _ _ _ _ _ _ q19 q5 (Int.ofNat 4) (Int.ofNat 4) rfl
                                              have q21 := Oom.fuse_left _ _ _ _ _ _ q20 q7 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                              have q22 := Oom.fuse_left _ _ _ _ _ _ q21 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q23 := Oom.fuse_left _ _ _ _ _ _ q22 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q24 := Oom.fuse_left _ _ _ _ _ _ q23 q13 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                              have q27 := Oom.fuse_cancel _ _ _ _ _ _ q19 q5 (Int.ofNat 4) (Int.negSucc 3) rfl
                                              have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q7 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                              have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 q13 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q33 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.E_eq c))
                                              let q35 := Oom.L (c.T * c.P)
                                              let q36 := Oom.L c.P
                                              let q37 := Oom.L c.T
                                              let q39 := Oom.dot (Int.negSucc 0) q35 Oom.dotZ
                                              have q40 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.T * c.P))
                                              have q42 := fun (q34 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q35 (Oom.dot (Int.ofNat 1) q36 (Oom.dot (Int.ofNat 1) q37 Oom.dotZ))))) (q38 : Oom.Miss false
                                                (Oom.dot (Int.negSucc 0) Oom.dotU q39)) => And.left q40 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q35 _ _ _ (@Oom.Order.step _ _ q37 q36 _ _ rfl) rfl) q34) q38
                                              have q43 := Oom.fuse_left _ _ _ _ _ _ q10 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q44 := Oom.fuse_right _ _ _ _ _ _ q43 q11 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q45 := Oom.fuse_left _ _ _ _ _ _ q44 q36 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q35 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q48 := Oom.fuse_left _ _ _ _ _ _ q28 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q49 := Oom.fuse_left _ _ _ _ _ _ q48 q37 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q50 := Oom.fuse_cancel _ _ _ _ _ _ q49 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 q36 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q53 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
                                              have q54 := Oom.fuse_right _ _ _ _ _ _ q4 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              let q55 := Oom.L (2 ^ c.dT)
                                              have q56 := Oom.fuse_left _ _ _ _ _ _ q54 q55 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q59 := Oom.fuse_cancel _ _ _ _ _ _ q19 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 q55 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q62 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q55 (Oom.dot (Int.ofNat 1) q9 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dT)))
                                              have q63 := Oom.fuse_pos _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q62
                                              have q64 := Oom.fuse_neg _ _ _ _ _ _ q58 rfl rfl rfl false false q63
                                              have q65 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q37 (Oom.dot (Int.ofNat 1) q55 Oom.dotZ)))) _ q53 q64
                                              have q66 := Oom.fuse_cancel _ _ _ _ _ _ q59 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q68 := Oom.fuse_pos _ _ _ _ _ _ q67 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q65)
                                              have q69 := Oom.fuse_right _ _ _ _ _ _ q8 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              let q70 := 2 ^ c.h
                                              let q71 := q70 * c.h
                                              let q72 := Oom.L (q71 / c.s ^ 4)
                                              have q73 := Oom.fuse_left _ _ _ _ _ _ q69 q72 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 q36 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              let q77 := Oom.L (c.s ^ 4)
                                              let q78 := Oom.L q71
                                              let q80 := Oom.dot (Int.negSucc 0) q72 Oom.dotZ
                                              have q82 := fun (q76 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q72 (Oom.dot (Int.negSucc 0) q77 (Oom.dot (Int.ofNat 1) q78 Oom.dotZ))))) (q79 : Oom.Miss false
                                                (Oom.dot (Int.negSucc 0) Oom.dotU q80)) => And.left (@Oom.Laws.L_div_up q71 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q72 _ _ _ (@Oom.Order.step _ _ q78 q77 _ _ rfl) rfl) q76) q79
                                              have q83 := Oom.fuse_left _ _ _ _ _ _ q69 q78 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q84 := Oom.fuse_left _ _ _ _ _ _ q83 q77 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q72 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q87 := Oom.fuse_left _ _ _ _ _ _ q27 q7 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                              have q88 := Oom.fuse_left _ _ _ _ _ _ q87 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q89 := Oom.fuse_left _ _ _ _ _ _ q88 q78 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q90 := Oom.fuse_cancel _ _ _ _ _ _ q89 q77 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q92 := Oom.fuse_cancel _ _ _ _ _ _ q19 q7 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                              have q93 := Oom.fuse_cancel _ _ _ _ _ _ q92 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q94 := Oom.fuse_cancel _ _ _ _ _ _ q93 q78 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              let q97 := Oom.L c.h
                                              let q98 := Oom.L q70
                                              let q100 := Oom.dot (Int.negSucc 0) q78 Oom.dotZ
                                              have q102 := fun (q96 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q78 (Oom.dot (Int.ofNat 1) q97 (Oom.dot (Int.ofNat 1) q98 Oom.dotZ))))) (q99 : Oom.Miss false
                                                (Oom.dot (Int.negSucc 0) Oom.dotU q100)) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q71)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q78 _ _ _
                                                (@Oom.Order.step _ _ q98 q97 _ _ rfl) rfl) q96) q99
                                              have q103 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                              have q104 := Oom.fuse_right _ _ _ _ _ _ q103 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q105 := Oom.fuse_left _ _ _ _ _ _ q104 q98 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q106 := Oom.fuse_left _ _ _ _ _ _ q105 q97 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q107 := Oom.fuse_cancel _ _ _ _ _ _ q106 q78 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q109 := Oom.fuse_left _ _ _ _ _ _ q92 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q110 := Oom.fuse_left _ _ _ _ _ _ q109 q98 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q111 := Oom.fuse_cancel _ _ _ _ _ _ q110 q97 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q112 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q113 := Oom.fuse_cancel _ _ _ _ _ _ q19 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q98 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q116 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q98 (Oom.dot (Int.ofNat 1) q11 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q70))
                                              have q117 := Oom.fuse_pos _ _ _ _ _ _ q115 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q116
                                              have q118 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.h_eq c))
                                              have q119 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                              have q120 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                                              have q121 := Oom.fuse_right _ _ _ _ _ _ q120 q7 (Int.ofNat 10000) (Int.negSucc 0) rfl
                                              let q122 := Oom.L c.p
                                              have q123 := Oom.fuse_left _ _ _ _ _ _ q121 q122 (Int.ofNat 10000) (Int.ofNat 1) rfl
                                              let q124 := Oom.L (c.p ^ shield 10000)
                                              have q125 := Oom.fuse_cancel _ _ _ _ _ _ q123 q124 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q126 := Oom.fuse_both _ _ _ _ _ _ q125 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q127 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                              have q128 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              let q129 := Oom.L (2 ^ c.dp)
                                              have q130 := Oom.fuse_left _ _ _ _ _ _ q128 q129 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 q122 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q133 := Oom.fuse_cancel _ _ _ _ _ _ q19 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q134 := Oom.fuse_cancel _ _ _ _ _ _ q133 q129 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q136 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q129 (Oom.dot (Int.ofNat 1) q7 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                                              have q137 := Oom.fuse_pos _ _ _ _ _ _ q135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q136
                                              have q138 := Oom.fuse_neg _ _ _ _ _ _ q132 rfl rfl rfl false false q137
                                              have q139 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q122 (Oom.dot (Int.ofNat 1) q129 Oom.dotZ)))) _ q127 q138
                                              have q140 := Oom.fuse_cancel _ _ _ _ _ _ q133 q122 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q142 := Oom.fuse_pos _ _ _ _ _ _ q141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q139)
                                              have q143 := Oom.fuse_neg _ _ _ _ _ _ q126 rfl rfl rfl false false q142
                                              have q144 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                                              have q145 := Oom.fuse_right _ _ _ _ _ _ q144 q5 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                                              have q146 := Oom.fuse_cancel _ _ _ _ _ _ q145 q7 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                              have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              let q149 := Oom.V (shield 1000000000000000000 * c.dS)
                                              have q151 := fun (q148 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q149 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q149 q5 _ _ rfl) q148)
                                              have q152 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                              have q153 := Oom.fuse_left _ _ _ _ _ _ q152 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                              have q154 := Oom.fuse_cancel _ _ _ _ _ _ q153 q149 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q155 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                              have q156 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q155
                                              let q158 := Oom.V (shield 1000000000000000000 * c.R)
                                              have q160 := fun (q157 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q158 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q158 _ _ _ rfl) q157)
                                              let q162 := Oom.V c.R
                                              let q163 := Oom.V (shield 1000000000000000000 * c.R0)
                                              have q165 := fun (q161 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q162 (Oom.dot (Int.negSucc 0) q163 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q163 q162 _ _ rfl) q161)
                                              have q166 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                              let q169 := Oom.V (shield 1000000000000000000 * c.M)
                                              have q171 := fun (q168 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q169 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q169 _ _ _ rfl) q168)
                                              have q172 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                              have q176 := fun (q174 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q174)
                                              have q177 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                              have q178 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q177)
                                              have q179 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q180 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                              have q181 := Oom.fuse_pos _ _ _ _ _ _ q180 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q178
                                              have q182 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q183 := Oom.fuse_cancel _ _ _ _ _ _ q182 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q184 := Oom.fuse_both _ _ _ _ _ _ q183 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                              have q185 := Oom.fuse_neg _ _ _ _ _ _ q184 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q181
                                              have q186 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q176 q185)
                                              have q187 := Oom.fuse_pos _ _ _ _ _ _ q173 rfl rfl rfl true _ Oom.miss_zero q186
                                              have q188 := Oom.fuse_left _ _ _ _ _ _ q152 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                              have q189 := Oom.fuse_cancel _ _ _ _ _ _ q188 q169 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q190 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                              have q191 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q190
                                              have q192 := Oom.fuse_neg _ _ _ _ _ _ q191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q187
                                              have q193 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q169 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q192
                                              have q194 := Oom.fuse_cancel _ _ _ _ _ _ q19 q169 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                              have q196 := Oom.fuse_pos _ _ _ _ _ _ q195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q193)
                                              have q197 := Oom.fuse_left _ _ _ _ _ _ q4 q169 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q190
                                              have q200 := Oom.fuse_neg _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q196
                                              have q201 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q171 q200)
                                              have q202 := Oom.fuse_pos _ _ _ _ _ _ q167 rfl rfl rfl true _ Oom.miss_zero q201
                                              have q203 := Oom.fuse_left _ _ _ _ _ _ q152 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                              have q204 := Oom.fuse_cancel _ _ _ _ _ _ q203 q163 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q205 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                              have q206 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q205
                                              have q207 := Oom.fuse_neg _ _ _ _ _ _ q206 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q202
                                              have q208 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q163 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q207
                                              have q209 := Oom.fuse_cancel _ _ _ _ _ _ q19 q163 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q210 := Oom.fuse_both _ _ _ _ _ _ q209 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                (Int.ofNat 0) rfl
                                              have q211 := Oom.fuse_pos _ _ _ _ _ _ q210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q208)
                                              have q212 := Oom.fuse_left _ _ _ _ _ _ q4 q163 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q213 := Oom.fuse_cancel _ _ _ _ _ _ q212 q162 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q214 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q205
                                              have q215 := Oom.fuse_neg _ _ _ _ _ _ q214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q211
                                              have q216 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q165 q215)
                                              have q217 := Oom.fuse_cancel _ _ _ _ _ _ q19 q162 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                (Int.ofNat 0) rfl
                                              have q219 := Oom.fuse_pos _ _ _ _ _ _ q218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q216
                                              have q220 := Oom.fuse_left _ _ _ _ _ _ q152 q162 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                              have q221 := Oom.fuse_cancel _ _ _ _ _ _ q220 q158 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q222 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                              have q223 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q222
                                              have q224 := Oom.fuse_neg _ _ _ _ _ _ q223 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q219
                                              have q225 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q158 (Oom.dot (Int.negSucc 999999999999999999) q162 Oom.dotZ)))) _
                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q224
                                              have q226 := Oom.fuse_cancel _ _ _ _ _ _ q19 q158 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                              have q228 := Oom.fuse_pos _ _ _ _ _ _ q227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q225)
                                              have q229 := Oom.fuse_left _ _ _ _ _ _ q4 q158 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q222
                                              have q232 := Oom.fuse_neg _ _ _ _ _ _ q231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q228
                                              have q233 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q160 q232)
                                              have q234 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                              have q236 := Oom.fuse_pos _ _ _ _ _ _ q235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q233
                                              have q237 := Oom.fuse_neg _ _ _ _ _ _ q156 rfl rfl rfl false false q236
                                              have q238 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q149 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q237
                                              have q239 := Oom.fuse_cancel _ _ _ _ _ _ q19 q149 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                              have q241 := Oom.fuse_pos _ _ _ _ _ _ q240 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q238)
                                              have q242 := Oom.fuse_left _ _ _ _ _ _ q4 q149 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q243 := Oom.fuse_cancel _ _ _ _ _ _ q242 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q244 := Oom.fuse_both _ _ _ _ _ _ q243 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q155
                                              have q245 := Oom.fuse_neg _ _ _ _ _ _ q244 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q241
                                              have q246 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q151 q245)
                                              have q247 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000)
                                                (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                              have q248 := Oom.fuse_cancel _ _ _ _ _ _ q247 q5 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q249 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                              have q250 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q249
                                              have q251 := Oom.fuse_pos _ _ _ _ _ _ q250 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q246
                                              let q253 := Oom.V (shield 1000000000000000000 * c.S)
                                              have q255 := fun (q252 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) q253 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q253 q7 _ _ rfl) q252)
                                              have q256 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                              have q257 := Oom.fuse_left _ _ _ _ _ _ q256 q253 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q258 := Oom.fuse_cancel _ _ _ _ _ _ q257 q7 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q259 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q260 := Oom.fuse_cancel _ _ _ _ _ _ q19 q5 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                              have q261 := Oom.fuse_cancel _ _ _ _ _ _ q260 q253 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q263 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q253 (Oom.dot (Int.negSucc 999999999999999999) q5 Oom.dotZ)))
                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                              have q264 := Oom.fuse_pos _ _ _ _ _ _ q262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q263
                                              have q265 := Oom.fuse_neg _ _ _ _ _ _ q259 rfl rfl rfl false false q264
                                              have q266 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q255 q265)
                                              have q267 := Oom.fuse_pos _ _ _ _ _ _ q147 rfl rfl rfl true _ q251 q266
                                              have q268 := Oom.fuse_cancel _ _ _ _ _ _ q103 q124 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q269 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q270 := Oom.fuse_neg _ _ _ _ _ _ q269 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q267
                                              let q271 := Oom.dot (Int.negSucc 0) q124 Oom.dotZ
                                              have q272 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q124 (Oom.dot (Int.ofNat 10000) q122 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                (Int.negSucc 0) Oom.dotU q271)) _ q119 q143 q270
                                              have q273 := Oom.fuse_cancel _ _ _ _ _ _ q92 q124 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q275 := Oom.fuse_pos _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q272)
                                              have q276 := Oom.fuse_left _ _ _ _ _ _ q103 q124 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q277 := Oom.fuse_cancel _ _ _ _ _ _ q276 q97 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q278 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q279 := Oom.fuse_neg _ _ _ _ _ _ q278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q275
                                              have q280 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q97 (Oom.dot (Int.ofNat 1) q124 Oom.dotZ)))) _ q118 q279
                                              have q281 := Oom.fuse_pos _ _ _ _ _ _ q112 rfl rfl rfl true _ q117 (Oom.FM.Forward.toHolds _ _ q280)
                                              have q282 := Oom.fuse_neg _ _ _ _ _ _ q108 rfl rfl rfl false false q281
                                              have q283 := Oom.fuse_left _ _ _ _ _ _ q19 q7 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                              have q284 := Oom.fuse_right _ _ _ _ _ _ q283 q9 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                              have q285 := Oom.fuse_cancel _ _ _ _ _ _ q284 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q286 := Oom.fuse_both _ _ _ _ _ _ q285 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q287 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                                              have q288 := Oom.fuse_both _ _ _ _ _ _ q287 q7 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                              have q289 := Oom.fuse_cancel _ _ _ _ _ _ q288 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q290 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q291 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                                              have q292 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999)
                                              have q293 := Oom.fuse_right _ _ _ _ _ _ q291 q5 (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q292
                                              have q294 := Oom.fuse_cancel _ _ _ _ _ _ q293 q7 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q295 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q296 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000)
                                                (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                              have q297 := Oom.fuse_cancel _ _ _ _ _ _ q296 q5 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q298 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                              have q299 := Oom.fuse_both _ _ _ _ _ _ q297 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q298
                                              have q300 := Oom.fuse_pos _ _ _ _ _ _ q299 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q246
                                              have q301 := Oom.fuse_pos _ _ _ _ _ _ q295 rfl rfl rfl true _ q300 q266
                                              let q303 := Oom.V (shield 1000000000000000000 * c.dJ)
                                              have q305 := fun (q302 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.negSucc 0) q303 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c)
                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q303 q9 _ _ rfl) q302)
                                              have q306 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                              have q307 := Oom.fuse_left _ _ _ _ _ _ q306 q303 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q308 := Oom.fuse_cancel _ _ _ _ _ _ q307 q9 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q309 := Oom.fuse_both _ _ _ _ _ _ q308 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q310 := Oom.fuse_right _ _ _ _ _ _ q152 q7 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                              have q311 := Oom.fuse_left _ _ _ _ _ _ q310 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                              have q312 := Oom.fuse_cancel _ _ _ _ _ _ q311 q303 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              let q315 := Oom.V (shield 1000000000000000000 * c.dp)
                                              have q317 := fun (q314 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) q315 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q315 _ _ _ rfl) q314)
                                              have q318 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                              have q319 := Oom.fuse_left _ _ _ _ _ _ q318 q315 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q320 := Oom.fuse_cancel _ _ _ _ _ _ q319 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q321 := Oom.fuse_both _ _ _ _ _ _ q320 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q322 := Oom.fuse_cancel _ _ _ _ _ _ q19 q7 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                              have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 q315 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q325 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q315 (Oom.dot (Int.negSucc 999999999999999999) q7 Oom.dotZ)))
                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                              have q326 := Oom.fuse_pos _ _ _ _ _ _ q324 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q325
                                              have q327 := Oom.fuse_neg _ _ _ _ _ _ q321 rfl rfl rfl false false q326
                                              have q328 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q317 q327)
                                              have q329 := Oom.fuse_cancel _ _ _ _ _ _ q322 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q330 := Oom.fuse_both _ _ _ _ _ _ q329 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q331 := Oom.fuse_pos _ _ _ _ _ _ q330 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q328
                                              have q332 := Oom.fuse_neg _ _ _ _ _ _ q313 rfl rfl rfl false false q331
                                              have q333 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q303 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _
                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q332
                                              have q334 := Oom.fuse_cancel _ _ _ _ _ _ q19 q7 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                              have q335 := Oom.fuse_cancel _ _ _ _ _ _ q334 q303 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q337 := Oom.fuse_pos _ _ _ _ _ _ q336 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q333)
                                              have q338 := Oom.fuse_neg _ _ _ _ _ _ q309 rfl rfl rfl false false q337
                                              have q339 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q305 q338)
                                              have q340 := Oom.fuse_pos _ _ _ _ _ _ q290 rfl rfl rfl true _ q301 q339
                                              let q342 := Oom.V (shield 1000000000000000000 * c.dT)
                                              have q344 := fun (q341 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) q342 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.h_lower c)
                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q342 q11 _ _ rfl) q341)
                                              have q345 := Oom.fuse_right _ _ _ _ _ _ q4 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                              have q346 := Oom.fuse_left _ _ _ _ _ _ q345 q342 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q347 := Oom.fuse_cancel _ _ _ _ _ _ q346 q11 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q348 := Oom.fuse_both _ _ _ _ _ _ q347 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q349 := Oom.fuse_cancel _ _ _ _ _ _ q19 q9 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                              have q350 := Oom.fuse_cancel _ _ _ _ _ _ q349 q342 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q351 := Oom.fuse_both _ _ _ _ _ _ q350 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q352 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q342 (Oom.dot (Int.negSucc 999999999999999999) q9 Oom.dotZ)))
                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                              have q353 := Oom.fuse_pos _ _ _ _ _ _ q351 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q352
                                              have q354 := Oom.fuse_neg _ _ _ _ _ _ q348 rfl rfl rfl false false q353
                                              have q355 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q344 q354)
                                              have q356 := Oom.fuse_pos _ _ _ _ _ _ q286 rfl rfl rfl true _ q340 q355
                                              have q357 := Oom.fuse_cancel _ _ _ _ _ _ q104 q78 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q358 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q359 := Oom.fuse_neg _ _ _ _ _ _ q358 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q356
                                              have q360 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q102 q282 q359)
                                              have q361 := Oom.fuse_pos _ _ _ _ _ _ q95 rfl rfl rfl true _ Oom.miss_zero q360
                                              have q362 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                              have q363 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                                              have q364 := Oom.fuse_right _ _ _ _ _ _ q363 q5 (Int.negSucc 3) (Int.ofNat 1) rfl
                                              let q365 := Oom.L c.s
                                              have q366 := Oom.fuse_left _ _ _ _ _ _ q364 q365 (Int.negSucc 3) (Int.negSucc 0) rfl
                                              have q367 := Oom.fuse_cancel _ _ _ _ _ _ q366 q77 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q368 := Oom.fuse_both _ _ _ _ _ _ q367 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              let q370 := Oom.L (2 ^ c.S)
                                              have q372 := fun (q369 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q365 (Oom.dot (Int.negSucc 0) q370 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q370 q365 _ _ rfl) q369)
                                              have q373 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q374 := Oom.fuse_left _ _ _ _ _ _ q373 q370 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q375 := Oom.fuse_cancel _ _ _ _ _ _ q374 q365 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q376 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q377 := Oom.fuse_cancel _ _ _ _ _ _ q19 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q378 := Oom.fuse_cancel _ _ _ _ _ _ q377 q370 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q379 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q380 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q370 (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S)))
                                              have q381 := Oom.fuse_pos _ _ _ _ _ _ q379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q380
                                              have q382 := Oom.fuse_neg _ _ _ _ _ _ q376 rfl rfl rfl false false q381
                                              have q383 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q372 q382)
                                              have q384 := Oom.fuse_cancel _ _ _ _ _ _ q377 q365 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q385 := Oom.fuse_both _ _ _ _ _ _ q384 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q386 := Oom.fuse_pos _ _ _ _ _ _ q385 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q383
                                              have q387 := Oom.fuse_neg _ _ _ _ _ _ q368 rfl rfl rfl false false q386
                                              have q388 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q77 (Oom.dot (Int.negSucc 3) q365 Oom.dotZ)))) _ q362 q387
                                              have q389 := Oom.fuse_pos _ _ _ _ _ _ q91 rfl rfl rfl true _ q361 (Oom.FM.Forward.toHolds _ _ q388)
                                              have q390 := Oom.fuse_neg _ _ _ _ _ _ q86 rfl rfl rfl false false q389
                                              have q391 := Oom.fuse_left _ _ _ _ _ _ q287 q5 (Int.ofNat 4) (Int.ofNat 4) rfl
                                              have q392 := Oom.fuse_both _ _ _ _ _ _ q391 q7 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                              have q393 := Oom.fuse_cancel _ _ _ _ _ _ q392 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q394 := Oom.fuse_both _ _ _ _ _ _ q393 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q395 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996)
                                                (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                              have q396 := Oom.fuse_cancel _ _ _ _ _ _ q395 q5 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q397 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                              have q398 := Oom.fuse_both _ _ _ _ _ _ q396 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q397
                                              have q399 := Oom.fuse_pos _ _ _ _ _ _ q398 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q246
                                              have q400 := Oom.fuse_both _ _ _ _ _ _ q291 q5 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
                                              have q401 := Oom.fuse_cancel _ _ _ _ _ _ q400 q7 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q402 := Oom.fuse_both _ _ _ _ _ _ q401 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q403 := Oom.fuse_pos _ _ _ _ _ _ q402 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q399 q266
                                              have q404 := Oom.fuse_pos _ _ _ _ _ _ q394 rfl rfl rfl true _ q403 q339
                                              have q405 := Oom.fuse_right _ _ _ _ _ _ q21 q9 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                              have q406 := Oom.fuse_cancel _ _ _ _ _ _ q405 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q407 := Oom.fuse_both _ _ _ _ _ _ q406 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q408 := Oom.fuse_pos _ _ _ _ _ _ q407 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q404 q355
                                              have q409 := Oom.fuse_cancel _ _ _ _ _ _ q69 q72 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q410 := Oom.fuse_both _ _ _ _ _ _ q409 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q411 := Oom.fuse_neg _ _ _ _ _ _ q410 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q408
                                              have q412 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q82 q390 q411)
                                              have q413 := Oom.fuse_cancel _ _ _ _ _ _ q28 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q414 := Oom.fuse_cancel _ _ _ _ _ _ q413 q72 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q415 := Oom.fuse_both _ _ _ _ _ _ q414 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q416 := Oom.fuse_pos _ _ _ _ _ _ q415 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q412
                                              have q417 := Oom.fuse_neg _ _ _ _ _ _ q75 rfl rfl rfl false false q416
                                              have q418 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q36 (Oom.dot (Int.ofNat 1) q72 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                                                (@Scale.P_eq c))) q417
                                              have q419 := Oom.fuse_pos _ _ _ _ _ _ q52 rfl rfl rfl true _ q68 (Oom.FM.Forward.toHolds _ _ q418)
                                              have q420 := Oom.fuse_neg _ _ _ _ _ _ q47 rfl rfl rfl false false q419
                                              have q421 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
                                              have q422 := Oom.fuse_left _ _ _ _ _ _ q421 q5 (Int.ofNat 4) (Int.ofNat 4) rfl
                                              have q423 := Oom.fuse_both _ _ _ _ _ _ q422 q7 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                                              have q424 := Oom.fuse_cancel _ _ _ _ _ _ q423 q9 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q425 := Oom.fuse_both _ _ _ _ _ _ q424 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q426 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000) (Int.ofNat 1)
                                              have q427 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995)
                                              have q428 := Oom.fuse_both _ _ _ _ _ _ q426 q5 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q427
                                              have q429 := Oom.fuse_cancel _ _ _ _ _ _ q428 q7 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q430 := Oom.fuse_both _ _ _ _ _ _ q429 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q431 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996)
                                                (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                              have q432 := Oom.fuse_cancel _ _ _ _ _ _ q431 q5 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q433 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                              have q434 := Oom.fuse_both _ _ _ _ _ _ q432 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q433
                                              have q435 := Oom.fuse_pos _ _ _ _ _ _ q434 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q246
                                              have q436 := Oom.fuse_pos _ _ _ _ _ _ q430 rfl rfl rfl true _ q435 q266
                                              have q437 := Oom.fuse_pos _ _ _ _ _ _ q425 rfl rfl rfl true _ q436 q339
                                              have q438 := Oom.fuse_both _ _ _ _ _ _ q21 q9 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                                              have q439 := Oom.fuse_cancel _ _ _ _ _ _ q438 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q440 := Oom.fuse_both _ _ _ _ _ _ q439 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q441 := Oom.fuse_pos _ _ _ _ _ _ q440 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q437 q355
                                              have q442 := Oom.fuse_cancel _ _ _ _ _ _ q12 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q443 := Oom.fuse_both _ _ _ _ _ _ q442 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q444 := Oom.fuse_neg _ _ _ _ _ _ q443 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q441
                                              have q445 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q42 q420 q444)
                                              have q446 := Oom.fuse_cancel _ _ _ _ _ _ q30 q35 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q447 := Oom.fuse_both _ _ _ _ _ _ q446 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q448 := Oom.fuse_pos _ _ _ _ _ _ q447 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q445
                                              have q449 := Oom.fuse_left _ _ _ _ _ _ q12 q35 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q450 := Oom.fuse_cancel _ _ _ _ _ _ q449 q13 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q451 := Oom.fuse_both _ _ _ _ _ _ q450 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q452 := Oom.fuse_neg _ _ _ _ _ _ q451 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q448
                                              have q453 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q13 (Oom.dot (Int.ofNat 1) q35 Oom.dotZ)))) _ q33 q452
                                              have q454 := Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q453)
                                              have q455 := Oom.fuse_pos _ _ _ _ _ _ q26 rfl rfl rfl true _ q454 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
                                              have q456 := Oom.fuse_neg _ _ _ _ _ _ q18 rfl rfl rfl false false q455
                                              have q457 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 2)
                                              have q458 := Oom.fuse_left _ _ _ _ _ _ q457 q5 (Int.ofNat 4) (Int.ofNat 2) rfl
                                              have q459 := Oom.fuse_both _ _ _ _ _ _ q458 q7 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 500000000000000000500000000000000000000000000000004999) rfl
                                              have q460 := Oom.fuse_cancel _ _ _ _ _ _ q459 q9 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q462 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000500000000000000000000000000000005000) (Int.ofNat 1)
                                              have q463 := @Eq.refl ℤ (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997)
                                              have q464 := Oom.fuse_both _ _ _ _ _ _ q462 q5 (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997) q463
                                              have q465 := Oom.fuse_cancel _ _ _ _ _ _ q464 q7 (Int.negSucc 500000000000000000500000000000000000000000000000004999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q467 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000500000000000000000000000000000004999999999999999999998)
                                                (Int.ofNat 500000000000000000500000000000000000000000000000004999999999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                              have q468 := Oom.fuse_cancel _ _ _ _ _ _ q467 q5 (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q469 := @Eq.refl ℤ (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                              have q470 := Oom.fuse_both _ _ _ _ _ _ q468 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q469
                                              have q471 := Oom.fuse_pos _ _ _ _ _ _ q470 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q246
                                              have q472 := Oom.fuse_pos _ _ _ _ _ _ q466 rfl rfl rfl true _ q471 q266
                                              have q473 := Oom.fuse_pos _ _ _ _ _ _ q461 rfl rfl rfl true _ q472 q339
                                              have q474 := Oom.fuse_both _ _ _ _ _ _ q439 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                                              have q475 := Oom.fuse_pos _ _ _ _ _ _ q474 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q473 q355
                                              have q476 := Oom.fuse_cancel _ _ _ _ _ _ q12 q16 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q477 := Oom.fuse_both _ _ _ _ _ _ q476 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                              have q478 := Oom.fuse_neg _ _ _ _ _ _ q477 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q475
                                              have q479 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000004)
                                              have q480 := Oom.fuse_cancel _ _ _ _ _ _ q479 q5 (Int.negSucc 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q481 := Oom.fuse_cancel _ _ _ _ _ _ q480 q7 (Int.ofNat 10000) (Int.negSucc 9999) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q482 := Oom.fuse_cancel _ _ _ _ _ _ q481 q9 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q483 := Oom.fuse_cancel _ _ _ _ _ _ q482 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q484 := Oom.fuse_cancel _ _ _ _ _ _ q483 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q485 := Oom.fuse_both _ _ _ _ _ _ q484 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000000000000000000000000000000000000000000000000000004) (Int.negSucc 0) rfl
                                              let q487 := Oom.L q2
                                              have q490 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.ofNat 4) (Int.negSucc 3) rfl
                                              have q491 := Oom.fuse_right _ _ _ _ _ _ q490 q7 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                              have q492 := Oom.fuse_right _ _ _ _ _ _ q491 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q493 := Oom.fuse_right _ _ _ _ _ _ q492 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q494 := Oom.fuse_left _ _ _ _ _ _ q493 q487 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q495 := Oom.fuse_cancel _ _ _ _ _ _ q494 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q496 := Oom.fuse_both _ _ _ _ _ _ q495 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000000000000000000000000000000000000000000000000000004)
                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000005) rfl
                                              have q497 := Oom.fuse_cancel _ _ _ _ _ _ q19 q5 (Int.negSucc 3) (Int.ofNat 4) rfl
                                              have q498 := Oom.fuse_cancel _ _ _ _ _ _ q497 q7 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                              have q499 := Oom.fuse_cancel _ _ _ _ _ _ q498 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q500 := Oom.fuse_cancel _ _ _ _ _ _ q499 q11 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q501 := Oom.fuse_cancel _ _ _ _ _ _ q500 q487 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q502 := Oom.fuse_both _ _ _ _ _ _ q501 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000005) (Int.negSucc 1000000000000000000000000000000000000000000000000000004)
                                                (Int.ofNat 0) rfl
                                              have q503 := Oom.fuse_left _ _ _ _ _ _ q493 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              let q504 := Oom.L (32 * c.r)
                                              have q505 := Oom.fuse_left _ _ _ _ _ _ q503 q504 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q506 := Oom.fuse_cancel _ _ _ _ _ _ q505 q487 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q507 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000005)
                                              have q508 := Oom.fuse_both _ _ _ _ _ _ q506 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000000000000000000000000000000000000000000000000000004)
                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000005) q507
                                              have q509 := Oom.fuse_left _ _ _ _ _ _ q19 q5 (Int.negSucc 3) (Int.negSucc 3) rfl
                                              have q510 := Oom.fuse_left _ _ _ _ _ _ q509 q7 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                                              have q511 := Oom.fuse_left _ _ _ _ _ _ q510 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q512 := Oom.fuse_left _ _ _ _ _ _ q511 q11 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q513 := Oom.fuse_left _ _ _ _ _ _ q512 q13 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q514 := Oom.fuse_cancel _ _ _ _ _ _ q513 q504 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q515 := Oom.fuse_both _ _ _ _ _ _ q514 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000005) (Int.negSucc 1000000000000000000000000000000000000000000000000000004)
                                                (Int.ofNat 0) rfl
                                              have q518 := fun (q516 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q13 q39))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.E_eq c)))
                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q35 q13 _ q39 rfl) q516)
                                              have q523 := fun (q519 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q35 (Oom.dot (Int.negSucc 0) q36 (Oom.dot (Int.negSucc 0) q37 Oom.dotZ))))) (q520 : Oom.Miss false
                                                (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q37 Oom.dotZ))) (q521 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q36 Oom.dotZ))) =>
                                                Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q35 _ _ _ (@Oom.Order.step _ _ q37 q36 _ _ rfl) rfl) q519) q520 q521
                                              have q524 := Oom.fuse_left _ _ _ _ _ _ q492 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q525 := Oom.fuse_right _ _ _ _ _ _ q524 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q526 := Oom.fuse_left _ _ _ _ _ _ q525 q36 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q527 := Oom.fuse_cancel _ _ _ _ _ _ q526 q35 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q528 := Oom.fuse_both _ _ _ _ _ _ q527 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q529 := Oom.fuse_left _ _ _ _ _ _ q498 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q530 := Oom.fuse_left _ _ _ _ _ _ q529 q37 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q531 := Oom.fuse_cancel _ _ _ _ _ _ q530 q11 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q532 := Oom.fuse_cancel _ _ _ _ _ _ q531 q36 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q533 := Oom.fuse_both _ _ _ _ _ _ q532 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q536 := fun (q534 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q37 (Oom.dot (Int.negSucc 0) q55 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                (Oom.eq_bwd _ _ (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q55 q37 _ _ rfl) q534)
                                              have q537 := Oom.fuse_right _ _ _ _ _ _ q4 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q538 := Oom.fuse_left _ _ _ _ _ _ q537 q55 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q539 := Oom.fuse_cancel _ _ _ _ _ _ q538 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q540 := Oom.fuse_both _ _ _ _ _ _ q539 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q541 := Oom.fuse_cancel _ _ _ _ _ _ q19 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q542 := Oom.fuse_cancel _ _ _ _ _ _ q541 q55 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q543 := Oom.fuse_both _ _ _ _ _ _ q542 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q544 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q55 (Oom.dot (Int.negSucc 0) q9 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT)))
                                              have q545 := Oom.fuse_pos _ _ _ _ _ _ q543 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q544
                                              have q546 := Oom.fuse_neg _ _ _ _ _ _ q540 rfl rfl rfl false false q545
                                              have q547 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q536 q546)
                                              have q548 := Oom.fuse_cancel _ _ _ _ _ _ q541 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q549 := Oom.fuse_both _ _ _ _ _ _ q548 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q550 := Oom.fuse_pos _ _ _ _ _ _ q549 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q547
                                              have q553 := fun (q551 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q36 q80))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@Scale.P_eq c)))
                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q72 q36 _ q80 rfl) q551)
                                              have q554 := Oom.fuse_right _ _ _ _ _ _ q491 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q555 := Oom.fuse_left _ _ _ _ _ _ q554 q72 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q556 := Oom.fuse_cancel _ _ _ _ _ _ q555 q36 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q557 := Oom.fuse_both _ _ _ _ _ _ q556 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              let q560 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q77 Oom.dotZ)
                                              have q561 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                              have q562 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q561)
                                              have q563 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q562)
                                              have q564 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q561)
                                              have q566 := fun (q558 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q72 (Oom.dot (Int.ofNat 1) q77 q100)))) (q559 : Oom.Miss false q560) =>
                                                Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul (Binary.pow c.h q561) q563) (Binary.pow 4 q564) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q72 _ _ _
                                                (@Oom.Order.step _ _ q78 q77 _ q100 rfl) rfl) q558) q559
                                              have q567 := Oom.fuse_left _ _ _ _ _ _ q554 q78 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q568 := Oom.fuse_left _ _ _ _ _ _ q567 q77 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q569 := Oom.fuse_cancel _ _ _ _ _ _ q568 q72 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q570 := Oom.fuse_both _ _ _ _ _ _ q569 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q571 := Oom.fuse_left _ _ _ _ _ _ q497 q7 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                                              have q572 := Oom.fuse_left _ _ _ _ _ _ q571 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q573 := Oom.fuse_left _ _ _ _ _ _ q572 q78 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q574 := Oom.fuse_cancel _ _ _ _ _ _ q573 q77 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q575 := Oom.fuse_both _ _ _ _ _ _ q574 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q576 := Oom.fuse_cancel _ _ _ _ _ _ q19 q7 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                              have q577 := Oom.fuse_cancel _ _ _ _ _ _ q576 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q578 := Oom.fuse_cancel _ _ _ _ _ _ q577 q78 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q579 := Oom.fuse_both _ _ _ _ _ _ q578 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              let q581 := Oom.dot (Int.negSucc 0) q98 Oom.dotZ
                                              have q585 := fun (q580 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q78 (Oom.dot (Int.negSucc 0) q97 q581)))) (q582 : Oom.Miss false (Oom.dot
                                                (Int.negSucc 0) Oom.dotU q581)) (q583 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q97 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                (@Oom.Order.ins _ q78 _ _ _ (@Oom.Order.step _ _ q98 q97 _ q581 rfl) rfl) q580) q582 q583
                                              have q586 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                              have q587 := Oom.fuse_right _ _ _ _ _ _ q586 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q588 := Oom.fuse_left _ _ _ _ _ _ q587 q98 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q589 := Oom.fuse_left _ _ _ _ _ _ q588 q97 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q590 := Oom.fuse_cancel _ _ _ _ _ _ q589 q78 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q591 := Oom.fuse_both _ _ _ _ _ _ q590 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q592 := Oom.fuse_left _ _ _ _ _ _ q576 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q593 := Oom.fuse_left _ _ _ _ _ _ q592 q98 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q594 := Oom.fuse_cancel _ _ _ _ _ _ q593 q97 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q595 := Oom.fuse_both _ _ _ _ _ _ q594 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q596 := Oom.fuse_cancel _ _ _ _ _ _ q19 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q597 := Oom.fuse_cancel _ _ _ _ _ _ q596 q98 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q598 := Oom.fuse_both _ _ _ _ _ _ q597 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q599 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q98 (Oom.dot (Int.negSucc 0) q11 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q70))
                                              have q600 := Oom.fuse_pos _ _ _ _ _ _ q598 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q599
                                              have q603 := fun (q601 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q97 q271))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.h_eq c)))
                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q124 q97 _ q271 rfl) q601)
                                              have q604 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                              have q605 := Oom.fuse_right _ _ _ _ _ _ q120 q7 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                              have q606 := Oom.fuse_left _ _ _ _ _ _ q605 q122 (Int.negSucc 9999) (Int.negSucc 0) rfl
                                              have q607 := Oom.fuse_cancel _ _ _ _ _ _ q606 q124 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q608 := Oom.fuse_both _ _ _ _ _ _ q607 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q611 := fun (q609 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q122 (Oom.dot (Int.negSucc 0) q129 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q129 q122 _ _ rfl) q609)
                                              have q612 := Oom.fuse_right _ _ _ _ _ _ q4 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q613 := Oom.fuse_left _ _ _ _ _ _ q612 q129 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q614 := Oom.fuse_cancel _ _ _ _ _ _ q613 q122 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q615 := Oom.fuse_both _ _ _ _ _ _ q614 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q616 := Oom.fuse_cancel _ _ _ _ _ _ q19 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q617 := Oom.fuse_cancel _ _ _ _ _ _ q616 q129 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q618 := Oom.fuse_both _ _ _ _ _ _ q617 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q619 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q129 (Oom.dot (Int.negSucc 0) q7 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                                              have q620 := Oom.fuse_pos _ _ _ _ _ _ q618 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q619
                                              have q621 := Oom.fuse_neg _ _ _ _ _ _ q615 rfl rfl rfl false false q620
                                              have q622 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q611 q621)
                                              have q623 := Oom.fuse_cancel _ _ _ _ _ _ q616 q122 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q624 := Oom.fuse_both _ _ _ _ _ _ q623 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q625 := Oom.fuse_pos _ _ _ _ _ _ q624 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q622
                                              have q626 := Oom.fuse_neg _ _ _ _ _ _ q608 rfl rfl rfl false false q625
                                              have q627 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q124 (Oom.dot (Int.negSucc 9999) q122 Oom.dotZ)))) _ q604 q626
                                              have q628 := Oom.fuse_cancel _ _ _ _ _ _ q576 q124 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q629 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q630 := Oom.fuse_pos _ _ _ _ _ _ q629 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q627)
                                              have q631 := Oom.fuse_left _ _ _ _ _ _ q586 q124 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q632 := Oom.fuse_cancel _ _ _ _ _ _ q631 q97 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q633 := Oom.fuse_both _ _ _ _ _ _ q632 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q634 := Oom.fuse_neg _ _ _ _ _ _ q633 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q630
                                              have q635 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q603 q634)
                                              have q636 := Oom.fuse_pos _ _ _ _ _ _ q595 rfl rfl rfl true _ q600 q635
                                              have q637 := Oom.fuse_neg _ _ _ _ _ _ q591 rfl rfl rfl false false q636
                                              have q638 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                              have q639 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                              have q640 := Oom.fuse_right _ _ _ _ _ _ q638 q5 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q639
                                              have q641 := Oom.fuse_cancel _ _ _ _ _ _ q640 q7 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q642 := Oom.fuse_both _ _ _ _ _ _ q641 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q643 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                              have q644 := Oom.fuse_cancel _ _ _ _ _ _ q643 q5 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q645 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                              have q646 := Oom.fuse_both _ _ _ _ _ _ q644 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q645
                                              have q647 := Oom.fuse_pos _ _ _ _ _ _ q646 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q246
                                              have q648 := Oom.fuse_pos _ _ _ _ _ _ q642 rfl rfl rfl false _ q647 q266
                                              have q649 := Oom.fuse_right _ _ _ _ _ _ q287 q7 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                              have q650 := Oom.fuse_cancel _ _ _ _ _ _ q649 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q651 := Oom.fuse_both _ _ _ _ _ _ q650 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q652 := Oom.fuse_pos _ _ _ _ _ _ q651 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q648 q339
                                              have q653 := Oom.fuse_right _ _ _ _ _ _ q19 q9 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                              have q654 := Oom.fuse_cancel _ _ _ _ _ _ q653 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q655 := Oom.fuse_both _ _ _ _ _ _ q654 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q656 := Oom.fuse_pos _ _ _ _ _ _ q655 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q652 q355
                                              have q657 := Oom.fuse_right _ _ _ _ _ _ q19 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q658 := Oom.fuse_cancel _ _ _ _ _ _ q657 q98 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q659 := Oom.fuse_both _ _ _ _ _ _ q658 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q660 := Oom.fuse_pos _ _ _ _ _ _ q659 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q656 q599
                                              let q661 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q78 (Oom.dot (Int.negSucc 0) q11 (Oom.dot (Int.negSucc 9999) q7 Oom.dotZ)))
                                              have q662 := Oom.FM.Forward.constImp (Oom.Miss false q661) _ q660
                                              have q663 := Oom.fuse_right _ _ _ _ _ _ q19 q7 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                              have q664 := Oom.fuse_cancel _ _ _ _ _ _ q663 q97 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q665 := Oom.fuse_both _ _ _ _ _ _ q664 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q666 := Oom.fuse_pos _ _ _ _ _ _ q250 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q246
                                              have q667 := Oom.fuse_pos _ _ _ _ _ _ q147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q666 q266
                                              have q668 := Oom.fuse_pos _ _ _ _ _ _ q665 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q667 q635
                                              have q669 := Oom.FM.Forward.constImp (Oom.Miss false q661) _ q668
                                              have q670 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q585 q637 q662 q669)
                                              have q671 := Oom.fuse_pos _ _ _ _ _ _ q579 rfl rfl rfl true _ Oom.miss_zero q670
                                              have q672 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                              have q673 := Oom.fuse_right _ _ _ _ _ _ q363 q5 (Int.ofNat 4) (Int.negSucc 0) rfl
                                              have q674 := Oom.fuse_left _ _ _ _ _ _ q673 q365 (Int.ofNat 4) (Int.ofNat 1) rfl
                                              have q675 := Oom.fuse_cancel _ _ _ _ _ _ q674 q77 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q676 := Oom.fuse_both _ _ _ _ _ _ q675 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q677 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                                              have q678 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q679 := Oom.fuse_left _ _ _ _ _ _ q678 q370 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q680 := Oom.fuse_cancel _ _ _ _ _ _ q679 q365 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q681 := Oom.fuse_both _ _ _ _ _ _ q680 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q682 := Oom.fuse_cancel _ _ _ _ _ _ q19 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q683 := Oom.fuse_cancel _ _ _ _ _ _ q682 q370 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q684 := Oom.fuse_both _ _ _ _ _ _ q683 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q685 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q370 (Oom.dot (Int.ofNat 1) q5 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S)))
                                              have q686 := Oom.fuse_pos _ _ _ _ _ _ q684 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q685
                                              have q687 := Oom.fuse_neg _ _ _ _ _ _ q681 rfl rfl rfl false false q686
                                              have q688 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q365 (Oom.dot (Int.ofNat 1) q370 Oom.dotZ)))) _ q677 q687
                                              have q689 := Oom.fuse_cancel _ _ _ _ _ _ q682 q365 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q690 := Oom.fuse_both _ _ _ _ _ _ q689 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q691 := Oom.fuse_pos _ _ _ _ _ _ q690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q688)
                                              have q692 := Oom.fuse_neg _ _ _ _ _ _ q676 rfl rfl rfl false false q691
                                              have q693 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                              have q694 := Oom.fuse_cancel _ _ _ _ _ _ q693 q5 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q695 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                              have q696 := Oom.fuse_both _ _ _ _ _ _ q694 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q695
                                              have q697 := Oom.fuse_pos _ _ _ _ _ _ q696 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q246
                                              have q698 := Oom.fuse_cancel _ _ _ _ _ _ q490 q77 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q699 := Oom.fuse_both _ _ _ _ _ _ q698 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q700 := Oom.fuse_neg _ _ _ _ _ _ q699 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q697
                                              have q701 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q77 (Oom.dot (Int.ofNat 4) q365 Oom.dotZ)))) (Oom.Miss false q560) _ q672 q692 q700
                                              have q702 := Oom.fuse_pos _ _ _ _ _ _ q575 rfl rfl rfl true _ q671 (Oom.FM.Forward.toHolds _ _ q701)
                                              have q703 := Oom.fuse_neg _ _ _ _ _ _ q570 rfl rfl rfl false false q702
                                              have q704 := Oom.fuse_right _ _ _ _ _ _ q19 q5 (Int.negSucc 3) (Int.negSucc 3) rfl
                                              have q705 := Oom.fuse_cancel _ _ _ _ _ _ q704 q77 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q706 := Oom.fuse_both _ _ _ _ _ _ q705 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q707 := Oom.fuse_pos _ _ _ _ _ _ q696 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q246
                                              have q708 := Oom.fuse_pos _ _ _ _ _ _ q706 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q707 (Oom.FM.Forward.toHolds _ _ q388)
                                              let q709 := Oom.dot (Int.negSucc 9999) q7 (Oom.dot (Int.ofNat 4) q5 Oom.dotZ)
                                              have q710 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q72 (Oom.dot (Int.negSucc 0) q11 q709)))) _ q708
                                              have q711 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q566 q703 q710)
                                              have q712 := Oom.fuse_cancel _ _ _ _ _ _ q498 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q713 := Oom.fuse_cancel _ _ _ _ _ _ q712 q72 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q714 := Oom.fuse_both _ _ _ _ _ _ q713 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q715 := Oom.fuse_pos _ _ _ _ _ _ q714 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q711
                                              have q716 := Oom.fuse_neg _ _ _ _ _ _ q557 rfl rfl rfl false false q715
                                              have q717 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q553 q716)
                                              have q718 := Oom.fuse_pos _ _ _ _ _ _ q533 rfl rfl rfl true _ q550 q717
                                              have q719 := Oom.fuse_neg _ _ _ _ _ _ q528 rfl rfl rfl false false q718
                                              have q720 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                                              have q721 := Oom.fuse_right _ _ _ _ _ _ q720 q5 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                              have q722 := Oom.fuse_cancel _ _ _ _ _ _ q721 q7 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q723 := Oom.fuse_both _ _ _ _ _ _ q722 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q724 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                              have q725 := Oom.fuse_cancel _ _ _ _ _ _ q724 q5 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q726 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                              have q727 := Oom.fuse_both _ _ _ _ _ _ q725 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q726
                                              have q728 := Oom.fuse_pos _ _ _ _ _ _ q727 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q246
                                              have q729 := Oom.fuse_pos _ _ _ _ _ _ q723 rfl rfl rfl false _ q728 q266
                                              have q730 := Oom.fuse_right _ _ _ _ _ _ q19 q7 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                              have q731 := Oom.fuse_cancel _ _ _ _ _ _ q730 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q732 := Oom.fuse_both _ _ _ _ _ _ q731 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q733 := Oom.fuse_pos _ _ _ _ _ _ q732 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q729 q339
                                              have q734 := Oom.fuse_right _ _ _ _ _ _ q19 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q735 := Oom.fuse_cancel _ _ _ _ _ _ q734 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q736 := Oom.fuse_both _ _ _ _ _ _ q735 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q737 := Oom.fuse_pos _ _ _ _ _ _ q736 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q733 q547
                                              let q738 := Oom.dot (Int.negSucc 0) q11 (Oom.dot (Int.negSucc 0) q9 q709)
                                              let q739 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q35 q738)
                                              have q740 := Oom.FM.Forward.constImp (Oom.Miss false q739) _ q737
                                              have q741 := Oom.fuse_right _ _ _ _ _ _ q19 q5 (Int.ofNat 4) (Int.ofNat 4) rfl
                                              have q742 := Oom.fuse_right _ _ _ _ _ _ q741 q7 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                              have q743 := Oom.fuse_right _ _ _ _ _ _ q742 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q744 := Oom.fuse_cancel _ _ _ _ _ _ q743 q36 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q745 := Oom.fuse_both _ _ _ _ _ _ q744 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q746 := Oom.fuse_pos _ _ _ _ _ _ q398 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q246
                                              have q747 := Oom.fuse_pos _ _ _ _ _ _ q402 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q746 q266
                                              have q748 := Oom.fuse_pos _ _ _ _ _ _ q394 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q747 q339
                                              have q749 := Oom.fuse_pos _ _ _ _ _ _ q407 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q748 q355
                                              have q750 := Oom.fuse_pos _ _ _ _ _ _ q745 rfl rfl rfl false _ q749 q717
                                              have q751 := Oom.FM.Forward.constImp (Oom.Miss false q739) _ q750
                                              have q752 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q523 q719 q740 q751)
                                              have q753 := Oom.fuse_cancel _ _ _ _ _ _ q500 q35 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q754 := Oom.fuse_both _ _ _ _ _ _ q753 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q755 := Oom.fuse_pos _ _ _ _ _ _ q754 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q752
                                              have q756 := Oom.fuse_left _ _ _ _ _ _ q493 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q757 := Oom.fuse_cancel _ _ _ _ _ _ q756 q13 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q758 := Oom.fuse_both _ _ _ _ _ _ q757 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q759 := Oom.fuse_neg _ _ _ _ _ _ q758 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q755
                                              have q760 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q518 q759)
                                              have q761 := Oom.fuse_cancel _ _ _ _ _ _ q500 q13 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q762 := Oom.fuse_both _ _ _ _ _ _ q761 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q763 := Oom.fuse_pos _ _ _ _ _ _ q762 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q760
                                              let q765 := Oom.L c.r
                                              have q769 := fun (q764 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q504 (Oom.dot (Int.negSucc 0) q765 (Oom.dot (Int.negSucc 0) (Oom.L 32) Oom.dotZ)))))
                                                (q766 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 32) Oom.dotZ))) (q767 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                (Int.negSucc 0) q765 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q504 _ _ _ (@Oom.Order.step _ _ _ q765 _ _ rfl) rfl) q764) q766 q767
                                              have q770 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L 32) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q771 := Oom.fuse_left _ _ _ _ _ _ q770 q765 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q772 := Oom.fuse_cancel _ _ _ _ _ _ q771 q504 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q773 := Oom.fuse_both _ _ _ _ _ _ q772 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000000000000000000000000000000000000000000000000000004)
                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000005) q507
                                              let q775 := Oom.L (2 ^ c.R)
                                              have q777 := fun (q774 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q765 (Oom.dot (Int.negSucc 0) q775 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                (Oom.eq_bwd _ _ (Scale.r_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q775 q765 _ _ rfl) q774)
                                              have q778 := Oom.fuse_left _ _ _ _ _ _ q4 q162 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q779 := Oom.fuse_cancel _ _ _ _ _ _ q778 q775 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q780 := Oom.fuse_both _ _ _ _ _ _ q779 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                              have q781 := Oom.fuse_neg _ _ _ _ _ _ q780 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q219
                                              have q782 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q775 (Oom.dot (Int.negSucc 0) q162 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                                (2 ^ c.R))) q781
                                              have q783 := Oom.fuse_cancel _ _ _ _ _ _ q19 q775 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q784 := Oom.fuse_both _ _ _ _ _ _ q783 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                (Int.ofNat 0) rfl
                                              have q785 := Oom.fuse_pos _ _ _ _ _ _ q784 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q782)
                                              have q786 := Oom.fuse_left _ _ _ _ _ _ q4 q775 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q787 := Oom.fuse_cancel _ _ _ _ _ _ q786 q765 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q788 := Oom.fuse_both _ _ _ _ _ _ q787 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q205
                                              have q789 := Oom.fuse_neg _ _ _ _ _ _ q788 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q785
                                              have q790 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q777 q789)
                                              have q791 := Oom.fuse_left _ _ _ _ _ _ q19 (Oom.L 32) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q792 := Oom.fuse_cancel _ _ _ _ _ _ q791 q765 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q793 := Oom.fuse_both _ _ _ _ _ _ q792 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000005) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                (Int.ofNat 5) rfl
                                              have q794 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L 32) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q795 := Oom.fuse_both _ _ _ _ _ _ q794 Oom.dotU (Int.ofNat 5) (Int.negSucc 4) (Int.ofNat 0) rfl
                                              have q796 := Oom.fuse_pos _ _ _ _ _ _ q795 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 32 rfl 5 (@Eq.refl Bool true)))
                                              have q797 := Oom.fuse_pos _ _ _ _ _ _ q793 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q796 q790
                                              have q798 := Oom.fuse_neg _ _ _ _ _ _ q773 rfl rfl rfl false false q797
                                              have q799 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 6)
                                              have q800 := Oom.fuse_cancel _ _ _ _ _ _ q799 (Oom.L 32) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q801 := Oom.fuse_both _ _ _ _ _ _ q800 Oom.dotU (Int.negSucc 0) (Int.negSucc 4) (Int.negSucc 0) rfl
                                              have q802 := Oom.fuse_pos _ _ _ _ _ _ q801 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 32 rfl 5 (@Eq.refl Bool true)))
                                              let q803 := Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000000004) Oom.dotU (Oom.dot (Int.ofNat 1) q504 Oom.dotZ)
                                              have q804 := Oom.FM.Forward.constImp (Oom.Miss false q803) _ q802
                                              have q805 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000001)
                                              have q806 := Oom.fuse_cancel _ _ _ _ _ _ q805 q765 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q807 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000)
                                              have q808 := Oom.fuse_both _ _ _ _ _ _ q806 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q807
                                              have q809 := Oom.fuse_pos _ _ _ _ _ _ q808 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q790
                                              have q810 := Oom.FM.Forward.constImp (Oom.Miss false q803) _ q809
                                              have q811 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q769 q798 q804 q810)
                                              have q812 := Oom.fuse_pos _ _ _ _ _ _ q515 rfl rfl rfl true _ q763 q811
                                              have q813 := Oom.fuse_neg _ _ _ _ _ _ q508 rfl rfl rfl false false q812
                                              have q814 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000006)
                                              have q815 := Oom.fuse_cancel _ _ _ _ _ _ q814 q504 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q816 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000005)
                                              have q817 := Oom.fuse_both _ _ _ _ _ _ q815 Oom.dotU (Int.negSucc 0) (Int.negSucc 1000000000000000000000000000000000000000000000000000004) (Int.negSucc 0) q816
                                              have q818 := Oom.fuse_pos _ _ _ _ _ _ q817 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q811
                                              let q819 := Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000000004) Oom.dotU (Oom.dot (Int.ofNat 1) q487 q738)
                                              have q820 := Oom.FM.Forward.constImp (Oom.Miss false q819) _ q818
                                              have q821 := Oom.fuse_right _ _ _ _ _ _ q742 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q822 := Oom.fuse_right _ _ _ _ _ _ q821 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q823 := Oom.fuse_cancel _ _ _ _ _ _ q822 q13 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q824 := Oom.fuse_both _ _ _ _ _ _ q823 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q825 := Oom.fuse_pos _ _ _ _ _ _ q434 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q246
                                              have q826 := Oom.fuse_pos _ _ _ _ _ _ q430 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q825 q266
                                              have q827 := Oom.fuse_pos _ _ _ _ _ _ q425 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q826 q339
                                              have q828 := Oom.fuse_pos _ _ _ _ _ _ q440 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q827 q355
                                              have q829 := Oom.fuse_pos _ _ _ _ _ _ q824 rfl rfl rfl false _ q828 q760
                                              have q830 := Oom.FM.Forward.constImp (Oom.Miss false q819) _ q829
                                              have q831 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q487 (Oom.dot (Int.negSucc 0) q504 (Oom.dot (Int.negSucc 0) q13 Oom.dotZ)))))
                                                (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q504 Oom.dotZ))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q13 Oom.dotZ))) _
                                                (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q2)) q813 q820 q830
                                              have q832 := Oom.fuse_pos _ _ _ _ _ _ q502 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q831)
                                              have q833 := Oom.fuse_neg _ _ _ _ _ _ q496 rfl rfl rfl true true q832
                                              have q837 := fun (q1 : Nat.lt q2 (2 * c.E)) => have q489 := (fun (q486 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot (Int.negSucc 0) q487 Oom.dotZ)))) =>
                                                And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q487 q16 _ _ rfl) q486) :); have q834 := (Oom.FM.Forward.toHolds _ _
                                                (Oom.FM.Forward.lift1 _ _ q489 q833) :); have q835 := (Oom.fuse_pos _ _ _ _ _ _ q485 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q834 :);
                                                (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q16 (Oom.dot (Int.ofNat 1) (Oom.L 2) (Oom.dot (Int.ofNat 1) q13 Oom.dotZ))))) (Oom.Miss false
                                                   (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q16 Oom.dotZ))) _ (And.left q3) q456 q478 q835 :)
                                              exact Nat.le_of_not_gt q837)
    unfold quality aim
    rw [show 64 * c.r * c.E = 2 * (32 * c.r * c.E) by ring]
    omega
  · have : n < 32 * c.r * c.E := by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := 32 * c.r * c.E
                                     let q4 := Oom.dot (Int.ofNat 1) (Oom.L n) Oom.dotZ
                                     let q5 := Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000001000000000000000000000000000000000000000000000000000004) Oom.dotU q4
                                     let q7 := Oom.dot (Int.negSucc 9999) (Oom.L n) Oom.dotZ
                                     let q8 := Oom.dot (Int.negSucc 0) Oom.dotU q7
                                     let q9 := Oom.dot (Int.negSucc 9998) (Oom.L n) Oom.dotZ
                                     have q12 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000)
                                       (Int.ofNat 10000000000000000010000000000000000000000000000000099999999999999999999960000000000000000000000000000000000010000000000000000000000000000000000000000000000000000050001)
                                     have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L n) (Int.negSucc 9999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q14 := @Eq.refl ℤ (Int.negSucc 10000000000000000010000000000000000000000000000000099999999999999999999960000000000000000000000000000000000010000000000000000000000000000000000000000000000000000050000)
                                     have q15 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.negSucc 0)
                                       (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000001000000000000000000000000000000000000000000000000000004) (Int.negSucc 0) q14
                                     have q17 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999)
                                       (Int.ofNat 10000000000000000010000000000000000000000000000000099989999999999999999960000000000000000000000000000000000010000000000000000000000000000000000000000000000000000050000)
                                     have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.L n) (Int.negSucc 9998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q19 := @Eq.refl ℤ (Int.negSucc 10000000000000000010000000000000000000000000000000099989999999999999999960000000000000000000000000000000000010000000000000000000000000000000000000000000000000000049999)
                                     have q20 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU
                                       (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999996000000000000000000000000000000000001000000000000000000000000000000000000000000000000000004)
                                       (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000001000000000000000000000000000000000000000000000000000004) (Int.negSucc 0) q19
                                     have q24 := fun (q3 : Oom.Miss false q5 → False) (q6 : Oom.Miss false q8 → Oom.Miss false (Oom.dot
                                       (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999996000000000000000000000000000000000001000000000000000000000000000000000000000000000000000004) Oom.dotU q9) → False) =>
                                       have q22 := (fun (q11 : Oom.Holds false q5) => have q16 := (Oom.fuse_pos _ _ _ _ _ _ q15 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false
                                       (Int.negSucc 0) rfl) q11 :); have q21 := (Oom.fuse_pos _ _ _ _ _ _ q20 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q11 :);
                                       (q6 q16 q21 :) :); (Oom.pivot _ _ (fun (q10 : Oom.Miss false q5) => q3 q10) q22 :)
                                     let q26 := Oom.V c.S
                                     let q27 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q26 Oom.dotZ)
                                     let q29 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q26 Oom.dotZ
                                     let q30 := Oom.dot (Int.negSucc 0) Oom.dotU q29
                                     let q31 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 9999999999999999999999) q26 Oom.dotZ)
                                     let q32 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 3) q26 Oom.dotZ)
                                     let q33 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) q26 Oom.dotZ
                                     let q34 := Oom.dot (Int.negSucc 0) Oom.dotU q33
                                     have q38 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                     have q39 := Oom.fuse_cancel _ _ _ _ _ _ q38 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q40 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q41 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q40
                                     have q43 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                     have q44 := Oom.fuse_cancel _ _ _ _ _ _ q43 q26 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q45 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q46 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q45
                                     have q48 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                     have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 q26 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q50 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q51 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q50
                                     have q53 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                     have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q55 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q56 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q55
                                     have q58 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                     have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 q26 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q60 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q61 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q60
                                     have q63 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996)
                                       (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                     have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 q26 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q65 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q66 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q65
                                     have q68 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                                     have q69 := Oom.fuse_left _ _ _ _ _ _ q68 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 q26 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q71 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000001000000000000000000000000000000000000000000000000000004)
                                     have q72 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000000000004)
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000001000000000000000000000000000000000000000000000000000004) q71
                                     have q76 := fun (q25 : Oom.Miss false q27 → False) (q28 : Oom.Miss false q30 → Oom.Miss false q31 → Oom.Miss false q32 → Oom.Miss false q34 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) q26 Oom.dotZ)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q26 Oom.dotZ)) → Oom.Miss false (Oom.dot
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000000004) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q26 q4)) → False)
                                       (q35 : Oom.Miss false q5) => have q74 := (fun (q37 : Oom.Holds false q27) => have q42 := (Oom.fuse_pos _ _ _ _ _ _ q41 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _
                                       (Oom.miss_neg false (Int.negSucc 0) rfl) q37 :); have q47 := (Oom.fuse_pos _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false
                                       (Int.negSucc 0) rfl) q37 :); have q52 := (Oom.fuse_pos _ _ _ _ _ _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q37 :);
                                       have q57 := (Oom.fuse_pos _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q37 :);
                                       have q62 := (Oom.fuse_pos _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q37 :);
                                       have q67 := (Oom.fuse_pos _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q37 :);
                                       have q73 := (Oom.fuse_pos _ _ _ _ _ _ q72 rfl rfl rfl false _ q35 q37 :); (q28 q42 q47 q52 q57 q62 q67 q73 :) :); (Oom.pivot _ _ (fun (q36 : Oom.Miss false q27) => q25 q36) q74 :)
                                     let q78 := Oom.V (shield 1000000000000000000 * c.dS)
                                     have q80 := fun (q77 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q26 (Oom.dot (Int.negSucc 0) q78 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q78 q26 _ _ rfl) q77)
                                     have q81 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                     have q82 := Oom.fuse_left _ _ _ _ _ _ q81 q78 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q84 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q85 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q84
                                     have q86 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                     have q87 := Oom.fuse_left _ _ _ _ _ _ q86 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                     have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 q78 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q84
                                     let q91 := Oom.V (shield 1000000000000000000 * c.R)
                                     have q93 := fun (q90 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q91 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q91 _ _ _ rfl) q90)
                                     let q95 := Oom.V c.R
                                     let q96 := Oom.V (shield 1000000000000000000 * c.R0)
                                     have q98 := fun (q94 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q95 (Oom.dot (Int.negSucc 0) q96 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q96 q95 _ _ rfl) q94)
                                     have q99 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                     have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                     let q103 := Oom.V (shield 1000000000000000000 * c.M)
                                     have q105 := fun (q102 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q103 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q103 _ _ _ rfl) q102)
                                     have q106 := Oom.fuse_cancel _ _ _ _ _ _ q99 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q107 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                     have q110 := fun (q108 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                       (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q108)
                                     have q111 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                     have q112 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q111)
                                     have q113 := Oom.fuse_cancel _ _ _ _ _ _ q99 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                     have q115 := Oom.fuse_pos _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q112
                                     have q116 := Oom.fuse_left _ _ _ _ _ _ q81 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q117 := Oom.fuse_cancel _ _ _ _ _ _ q116 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                     have q119 := Oom.fuse_neg _ _ _ _ _ _ q118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q115
                                     have q120 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q110 q119)
                                     have q121 := Oom.fuse_pos _ _ _ _ _ _ q107 rfl rfl rfl true _ Oom.miss_zero q120
                                     have q122 := Oom.fuse_left _ _ _ _ _ _ q86 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                     have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 q103 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q124 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                     have q125 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q124
                                     have q126 := Oom.fuse_neg _ _ _ _ _ _ q125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q121
                                     have q127 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q103 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q126
                                     have q128 := Oom.fuse_cancel _ _ _ _ _ _ q99 q103 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                     have q130 := Oom.fuse_pos _ _ _ _ _ _ q129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q127)
                                     have q131 := Oom.fuse_left _ _ _ _ _ _ q81 q103 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q132 := Oom.fuse_cancel _ _ _ _ _ _ q131 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q133 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q124
                                     have q134 := Oom.fuse_neg _ _ _ _ _ _ q133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q130
                                     have q135 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q105 q134)
                                     have q136 := Oom.fuse_pos _ _ _ _ _ _ q101 rfl rfl rfl true _ Oom.miss_zero q135
                                     have q137 := Oom.fuse_left _ _ _ _ _ _ q86 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                     have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 q96 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q139 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                     have q140 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q139
                                     have q141 := Oom.fuse_neg _ _ _ _ _ _ q140 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q136
                                     have q142 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q96 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q141
                                     have q143 := Oom.fuse_cancel _ _ _ _ _ _ q99 q96 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 0) rfl
                                     have q145 := Oom.fuse_pos _ _ _ _ _ _ q144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q142)
                                     have q146 := Oom.fuse_left _ _ _ _ _ _ q81 q96 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q147 := Oom.fuse_cancel _ _ _ _ _ _ q146 q95 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q139
                                     have q149 := Oom.fuse_neg _ _ _ _ _ _ q148 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q145
                                     have q150 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q98 q149)
                                     have q151 := Oom.fuse_cancel _ _ _ _ _ _ q99 q95 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 0) rfl
                                     have q153 := Oom.fuse_pos _ _ _ _ _ _ q152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q150
                                     have q154 := Oom.fuse_left _ _ _ _ _ _ q86 q95 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                     have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 q91 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q156 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q157 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q156
                                     have q158 := Oom.fuse_neg _ _ _ _ _ _ q157 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q153
                                     have q159 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q91 (Oom.dot (Int.negSucc 999999999999999999) q95 Oom.dotZ)))) _
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q158
                                     have q160 := Oom.fuse_cancel _ _ _ _ _ _ q99 q91 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                     have q162 := Oom.fuse_pos _ _ _ _ _ _ q161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q159)
                                     have q163 := Oom.fuse_left _ _ _ _ _ _ q81 q91 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q164 := Oom.fuse_cancel _ _ _ _ _ _ q163 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q156
                                     have q166 := Oom.fuse_neg _ _ _ _ _ _ q165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q162
                                     have q167 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q93 q166)
                                     have q168 := Oom.fuse_cancel _ _ _ _ _ _ q99 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                     have q170 := Oom.fuse_pos _ _ _ _ _ _ q169 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q167
                                     have q171 := Oom.fuse_neg _ _ _ _ _ _ q89 rfl rfl rfl false false q170
                                     have q172 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q78 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q171
                                     have q173 := Oom.fuse_cancel _ _ _ _ _ _ q99 q78 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q174 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                     have q175 := Oom.fuse_pos _ _ _ _ _ _ q174 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q172)
                                     have q176 := Oom.fuse_neg _ _ _ _ _ _ q85 rfl rfl rfl false false q175
                                     let q178 := Oom.L (c.s ^ 4)
                                     let q179 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q178 (Oom.dot (Int.ofNat 4) q26 Oom.dotZ))
                                     let q181 := Oom.dot (Int.ofNat 1) q178 (Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q26 Oom.dotZ)
                                     let q182 := Oom.dot (Int.negSucc 0) Oom.dotU q181
                                     let q183 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q178 (Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999999) q26 Oom.dotZ))
                                     let q184 := Oom.dot (Int.ofNat 1) q178 (Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999999) q26 q4)
                                     let q185 := Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000000004) Oom.dotU q184
                                     have q195 := Oom.fuse_both _ _ _ _ _ _ q99 q26 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 4)
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
                                     have q196 := Oom.fuse_cancel _ _ _ _ _ _ q195 q178 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q197 := Oom.fuse_both _ _ _ _ _ _ q196 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q199 := Oom.fuse_both _ _ _ _ _ _ q99 q26 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999999) (Int.ofNat 4)
                                       (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) rfl
                                     have q200 := Oom.fuse_cancel _ _ _ _ _ _ q199 q178 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q201 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q203 := Oom.fuse_left _ _ _ _ _ _ q99 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q204 := Oom.fuse_both _ _ _ _ _ _ q203 q26 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999999) (Int.ofNat 4)
                                       (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) rfl
                                     have q205 := Oom.fuse_cancel _ _ _ _ _ _ q204 q178 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q206 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000004)
                                     have q207 := Oom.fuse_both _ _ _ _ _ _ q205 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000000000004) (Int.ofNat 0)
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000000004) q206
                                     have q211 := fun (q177 : Oom.Miss false q179 → False)
                                       (q180 : Oom.Miss false q30 → Oom.Miss false q31 → Oom.Miss false q32 → Oom.Miss false q34 → Oom.Miss false q182 → Oom.Miss false q183 → Oom.Miss false q185 → False) (q186 : Oom.Miss false q30)
                                       (q187 : Oom.Miss false q31) (q188 : Oom.Miss false q32) (q189 : Oom.Miss false q34) (q190 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) q26 Oom.dotZ))) (q191 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q26 Oom.dotZ))) (q192 : Oom.Miss false (Oom.dot
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000000004) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q26 q4))) =>
                                       have q209 := (fun (q194 : Oom.Holds false q179) => have q198 := (Oom.fuse_pos _ _ _ _ _ _ q197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q190 q194 :);
                                       have q202 := (Oom.fuse_pos _ _ _ _ _ _ q201 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q191 q194 :);
                                       have q208 := (Oom.fuse_pos _ _ _ _ _ _ q207 rfl rfl rfl false _ q192 q194 :); (q180 q186 q187 q188 q189 q198 q202 q208 :) :); (Oom.pivot _ _ (fun (q193 : Oom.Miss false q179) => q177 q193) q209 :)
                                     have q212 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                     have q213 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                                     have q214 := Oom.fuse_right _ _ _ _ _ _ q213 q26 (Int.ofNat 4) (Int.negSucc 0) rfl
                                     let q215 := Oom.L c.s
                                     have q216 := Oom.fuse_left _ _ _ _ _ _ q214 q215 (Int.ofNat 4) (Int.ofNat 1) rfl
                                     have q217 := Oom.fuse_cancel _ _ _ _ _ _ q216 q178 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q219 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                                     have q220 := Oom.fuse_right _ _ _ _ _ _ q81 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     let q221 := Oom.L (2 ^ c.S)
                                     have q222 := Oom.fuse_left _ _ _ _ _ _ q220 q221 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q223 := Oom.fuse_cancel _ _ _ _ _ _ q222 q215 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q224 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q225 := Oom.fuse_cancel _ _ _ _ _ _ q99 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q226 := Oom.fuse_cancel _ _ _ _ _ _ q225 q221 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q228 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q221 (Oom.dot (Int.ofNat 1) q26 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S)))
                                     have q229 := Oom.fuse_pos _ _ _ _ _ _ q227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q228
                                     have q230 := Oom.fuse_neg _ _ _ _ _ _ q224 rfl rfl rfl false false q229
                                     have q231 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q215 (Oom.dot (Int.ofNat 1) q221 Oom.dotZ)))) _ q219 q230
                                     have q232 := Oom.fuse_cancel _ _ _ _ _ _ q225 q215 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q234 := Oom.fuse_pos _ _ _ _ _ _ q233 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q231)
                                     have q235 := Oom.fuse_neg _ _ _ _ _ _ q218 rfl rfl rfl false false q234
                                     have q236 := Oom.fuse_right _ _ _ _ _ _ q81 q26 (Int.ofNat 4) (Int.negSucc 3) rfl
                                     have q237 := Oom.fuse_cancel _ _ _ _ _ _ q236 q178 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q239 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q80 q176)
                                     have q240 := Oom.fuse_pos _ _ _ _ _ _ q51 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q239
                                     have q241 := Oom.fuse_neg _ _ _ _ _ _ q238 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q240
                                     let q242 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q178 Oom.dotZ)
                                     have q243 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q178 (Oom.dot (Int.ofNat 4) q215 Oom.dotZ)))) (Oom.Miss false q242) _ q212 q235 q241
                                     let q245 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q178 (Oom.dot (Int.negSucc 3) q26 Oom.dotZ))
                                     have q256 := Oom.fuse_right _ _ _ _ _ _ q99 q26 (Int.negSucc 3) (Int.negSucc 3) rfl
                                     have q257 := Oom.fuse_cancel _ _ _ _ _ _ q256 q178 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q262 := fun (q244 : Oom.Miss false q245 → False)
                                       (q246 : Oom.Miss false q30 → Oom.Miss false q31 → Oom.Miss false q242 → Oom.Miss false q34 → Oom.Miss false q182 → Oom.Miss false q183 → Oom.Miss false q185 → False) (q247 : Oom.Miss false q30)
                                       (q248 : Oom.Miss false q31) (q249 : Oom.Miss false q32) (q250 : Oom.Miss false q34) (q251 : Oom.Miss false q182) (q252 : Oom.Miss false q183) (q253 : Oom.Miss false q185) => have q260 := (fun
                                       (q255 : Oom.Holds false q245) => have q259 := (Oom.fuse_pos _ _ _ _ _ _ q258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q249 q255 :);
                                       (q246 q247 q248 q259 q250 q251 q252 q253 :) :); (Oom.pivot _ _ (fun (q254 : Oom.Miss false q245) => q244 q254) q260 :)
                                     have q263 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                     have q264 := Oom.fuse_right _ _ _ _ _ _ q213 q26 (Int.negSucc 3) (Int.ofNat 1) rfl
                                     have q265 := Oom.fuse_left _ _ _ _ _ _ q264 q215 (Int.negSucc 3) (Int.negSucc 0) rfl
                                     have q266 := Oom.fuse_cancel _ _ _ _ _ _ q265 q178 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q267 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q270 := fun (q268 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q215 (Oom.dot (Int.negSucc 0) q221 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                       (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q221 q215 _ _ rfl) q268)
                                     have q271 := Oom.fuse_right _ _ _ _ _ _ q81 q26 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q272 := Oom.fuse_left _ _ _ _ _ _ q271 q221 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q273 := Oom.fuse_cancel _ _ _ _ _ _ q272 q215 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q275 := Oom.fuse_cancel _ _ _ _ _ _ q99 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q276 := Oom.fuse_cancel _ _ _ _ _ _ q275 q221 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q277 := Oom.fuse_both _ _ _ _ _ _ q276 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q278 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q221 (Oom.dot (Int.negSucc 0) q26 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S)))
                                     have q279 := Oom.fuse_pos _ _ _ _ _ _ q277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q278
                                     have q280 := Oom.fuse_neg _ _ _ _ _ _ q274 rfl rfl rfl false false q279
                                     have q281 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q270 q280)
                                     have q282 := Oom.fuse_cancel _ _ _ _ _ _ q275 q215 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q284 := Oom.fuse_pos _ _ _ _ _ _ q283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q281
                                     have q285 := Oom.fuse_neg _ _ _ _ _ _ q267 rfl rfl rfl false false q284
                                     have q286 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q178 (Oom.dot (Int.negSucc 3) q215 Oom.dotZ)))) _ q263 q285
                                     let q288 := Oom.L (32 * c.r)
                                     let q289 := Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000000004) Oom.dotU (Oom.dot (Int.ofNat 1) q288 Oom.dotZ)
                                     let q291 := Oom.dot (Int.negSucc 0) q288 Oom.dotZ
                                     let q292 := Oom.dot (Int.negSucc 0) Oom.dotU q291
                                     have q302 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000006)
                                     have q303 := Oom.fuse_cancel _ _ _ _ _ _ q302 q288 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q304 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000005)
                                     have q305 := Oom.fuse_both _ _ _ _ _ _ q303 Oom.dotU (Int.negSucc 0) (Int.negSucc 1000000000000000000000000000000000000000000000000000004) (Int.negSucc 0) q304
                                     have q307 := Oom.fuse_left _ _ _ _ _ _ q203 q26 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999999)
                                       (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999999) rfl
                                     have q308 := Oom.fuse_left _ _ _ _ _ _ q307 q178 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q309 := Oom.fuse_cancel _ _ _ _ _ _ q308 q288 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q310 := Oom.fuse_both _ _ _ _ _ _ q309 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000000000000000000000000000000000000000000000000000004)
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000000004) rfl
                                     have q314 := fun (q287 : Oom.Miss false q289 → False)
                                       (q290 : Oom.Miss false q30 → Oom.Miss false q31 → Oom.Miss false q242 → Oom.Miss false q34 → Oom.Miss false q182 → Oom.Miss false q292 → Oom.Miss false q183 → Oom.Miss false (Oom.dot
                                       (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q288 q184)) → False) (q293 : Oom.Miss false q30) (q294 : Oom.Miss false q31) (q295 : Oom.Miss false q242) (q296 : Oom.Miss false q34)
                                       (q297 : Oom.Miss false q182) (q298 : Oom.Miss false q183) (q299 : Oom.Miss false q185) => have q312 := (fun (q301 : Oom.Holds false q289) => have q306 := (Oom.fuse_pos _ _ _ _ _ _ q305
                                       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q301 :); have q311 := (Oom.fuse_pos _ _ _ _ _ _ q310 rfl rfl rfl false _ q299 q301 :);
                                       (q290 q293 q294 q295 q296 q297 q306 q298 q311 :) :); (Oom.pivot _ _ (fun (q300 : Oom.Miss false q289) => q287 q300) q312 :)
                                     let q316 := Oom.L c.r
                                     have q320 := fun (q315 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q288 (Oom.dot (Int.negSucc 0) q316 (Oom.dot (Int.negSucc 0) (Oom.L 32) Oom.dotZ))))) (q317 : Oom.Miss false
                                       (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 32) Oom.dotZ))) (q318 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q316 Oom.dotZ))) =>
                                       Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q288 _ _ _ (@Oom.Order.step _ _ _ q316 _ _ rfl) rfl) q315) q317 q318
                                     have q321 := Oom.fuse_left _ _ _ _ _ _ q81 (Oom.L 32) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q322 := Oom.fuse_left _ _ _ _ _ _ q321 q316 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 q288 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q324 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000005)
                                     have q325 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000000000000000000000000000000000000000000000000000004)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000005) q324
                                     let q327 := Oom.L (2 ^ c.R)
                                     have q329 := fun (q326 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q316 (Oom.dot (Int.negSucc 0) q327 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                       (Scale.r_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q327 q316 _ _ rfl) q326)
                                     have q330 := Oom.fuse_left _ _ _ _ _ _ q81 q95 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q331 := Oom.fuse_cancel _ _ _ _ _ _ q330 q327 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                     have q333 := Oom.fuse_neg _ _ _ _ _ _ q332 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q153
                                     have q334 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q327 (Oom.dot (Int.negSucc 0) q95 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                       (2 ^ c.R))) q333
                                     have q335 := Oom.fuse_cancel _ _ _ _ _ _ q99 q327 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 0) rfl
                                     have q337 := Oom.fuse_pos _ _ _ _ _ _ q336 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q334)
                                     have q338 := Oom.fuse_left _ _ _ _ _ _ q81 q327 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q339 := Oom.fuse_cancel _ _ _ _ _ _ q338 q316 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q340 := Oom.fuse_both _ _ _ _ _ _ q339 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q139
                                     have q341 := Oom.fuse_neg _ _ _ _ _ _ q340 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q337
                                     have q342 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q329 q341)
                                     have q343 := Oom.fuse_left _ _ _ _ _ _ q99 (Oom.L 32) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q344 := Oom.fuse_cancel _ _ _ _ _ _ q343 q316 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q345 := Oom.fuse_both _ _ _ _ _ _ q344 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000005) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 5) rfl
                                     have q346 := Oom.fuse_cancel _ _ _ _ _ _ q99 (Oom.L 32) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q347 := Oom.fuse_both _ _ _ _ _ _ q346 Oom.dotU (Int.ofNat 5) (Int.negSucc 4) (Int.ofNat 0) rfl
                                     have q348 := Oom.fuse_pos _ _ _ _ _ _ q347 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 32 rfl 5 (@Eq.refl Bool true)))
                                     have q349 := Oom.fuse_pos _ _ _ _ _ _ q345 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q348 q342
                                     have q350 := Oom.fuse_neg _ _ _ _ _ _ q325 rfl rfl rfl false false q349
                                     have q351 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 6)
                                     have q352 := Oom.fuse_cancel _ _ _ _ _ _ q351 (Oom.L 32) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q353 := Oom.fuse_both _ _ _ _ _ _ q352 Oom.dotU (Int.negSucc 0) (Int.negSucc 4) (Int.negSucc 0) rfl
                                     have q354 := Oom.fuse_pos _ _ _ _ _ _ q353 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 32 rfl 5 (@Eq.refl Bool true)))
                                     have q355 := Oom.FM.Forward.constImp (Oom.Miss false q289) _ q354
                                     have q356 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000001)
                                     have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 q316 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q358 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000)
                                     have q359 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q358
                                     have q360 := Oom.fuse_pos _ _ _ _ _ _ q359 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q342
                                     have q361 := Oom.FM.Forward.constImp (Oom.Miss false q289) _ q360
                                     let q363 := Oom.L c.T
                                     let q364 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q363 q33)
                                     let q366 := Oom.dot (Int.negSucc 0) q363 Oom.dotZ
                                     let q367 := Oom.dot (Int.negSucc 0) Oom.dotU q366
                                     have q378 := Oom.fuse_right _ _ _ _ _ _ q99 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                     have q379 := Oom.fuse_cancel _ _ _ _ _ _ q378 q363 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q380 := Oom.fuse_both _ _ _ _ _ _ q379 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q382 := Oom.fuse_both _ _ _ _ _ _ q99 q26 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999999) rfl
                                     have q383 := Oom.fuse_left _ _ _ _ _ _ q382 q178 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q384 := Oom.fuse_cancel _ _ _ _ _ _ q383 q363 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q385 := Oom.fuse_both _ _ _ _ _ _ q384 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q387 := Oom.fuse_both _ _ _ _ _ _ q203 q26 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999)
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999999) rfl
                                     have q388 := Oom.fuse_left _ _ _ _ _ _ q387 q178 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q389 := Oom.fuse_left _ _ _ _ _ _ q388 q288 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q390 := Oom.fuse_cancel _ _ _ _ _ _ q389 q363 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q391 := Oom.fuse_both _ _ _ _ _ _ q390 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q395 := fun (q362 : Oom.Miss false q364 → False)
                                       (q365 : Oom.Miss false q30 → Oom.Miss false q31 → Oom.Miss false q242 → Oom.Miss false q367 → Oom.Miss false q182 → Oom.Miss false q292 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 0) q363 q181)) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q363 (Oom.dot (Int.negSucc 0) q288 (Oom.dot (Int.ofNat 1) q178 (Oom.dot
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q26 q4))))) → False) (q368 : Oom.Miss false q30) (q369 : Oom.Miss false q31) (q370 : Oom.Miss false q242)
                                       (q371 : Oom.Miss false q34) (q372 : Oom.Miss false q182) (q373 : Oom.Miss false q292) (q374 : Oom.Miss false q183) (q375 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 0) q288 q184))) => have q393 := (fun (q377 : Oom.Holds false q364) => have q381 := (Oom.fuse_pos _ _ _ _ _ _ q380 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                       (@Eq.refl Bool true) false _ q371 q377 :); have q386 := (Oom.fuse_pos _ _ _ _ _ _ q385 rfl rfl rfl false _ q374 q377 :); have q392 := (Oom.fuse_pos _ _ _ _ _ _ q391 rfl rfl rfl false _ q375 q377 :);
                                       (q365 q368 q369 q370 q381 q372 q373 q386 q392 :) :); (Oom.pivot _ _ (fun (q376 : Oom.Miss false q364) => q362 q376) q393 :)
                                     let q397 := Oom.L (2 ^ c.dT)
                                     have q399 := fun (q396 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q363 (Oom.dot (Int.negSucc 0) q397 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                       (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q397 q363 _ _ rfl) q396)
                                     have q400 := Oom.fuse_right _ _ _ _ _ _ q81 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                     have q401 := Oom.fuse_left _ _ _ _ _ _ q400 q397 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q402 := Oom.fuse_cancel _ _ _ _ _ _ q401 q363 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q403 := Oom.fuse_both _ _ _ _ _ _ q402 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     let q405 := Oom.V c.dT
                                     let q406 := Oom.V (shield 1000000000000000000 * c.dJ)
                                     have q408 := fun (q404 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q405 (Oom.dot (Int.negSucc 0) q406 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c)
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q406 q405 _ _ rfl) q404)
                                     have q409 := Oom.fuse_right _ _ _ _ _ _ q86 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                     have q410 := Oom.fuse_left _ _ _ _ _ _ q409 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                     have q411 := Oom.fuse_cancel _ _ _ _ _ _ q410 q406 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q412 := Oom.fuse_both _ _ _ _ _ _ q411 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     let q414 := Oom.V (shield 1000000000000000000 * c.dp)
                                     have q416 := fun (q413 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) q414 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q414 _ _ _ rfl) q413)
                                     have q417 := Oom.fuse_right _ _ _ _ _ _ q81 q26 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                     have q418 := Oom.fuse_left _ _ _ _ _ _ q417 q414 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q421 := Oom.fuse_right _ _ _ _ _ _ q86 q26 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                     let q422 := Oom.V c.dp
                                     have q423 := Oom.fuse_left _ _ _ _ _ _ q421 q422 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                     have q424 := Oom.fuse_cancel _ _ _ _ _ _ q423 q414 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q425 := Oom.fuse_both _ _ _ _ _ _ q424 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     let q427 := Oom.V (shield 1000000000000000000 * c.S)
                                     have q429 := fun (q426 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q422 (Oom.dot (Int.negSucc 0) q427 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q427 q422 _ _ rfl) q426)
                                     have q430 := Oom.fuse_right _ _ _ _ _ _ q81 q26 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                     have q431 := Oom.fuse_left _ _ _ _ _ _ q430 q427 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q432 := Oom.fuse_cancel _ _ _ _ _ _ q431 q422 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q433 := Oom.fuse_both _ _ _ _ _ _ q432 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q434 := Oom.fuse_cancel _ _ _ _ _ _ q99 q26 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                     have q435 := Oom.fuse_cancel _ _ _ _ _ _ q434 q427 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q436 := Oom.fuse_both _ _ _ _ _ _ q435 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q437 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q427 (Oom.dot (Int.negSucc 999999999999999999) q26 Oom.dotZ)))
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                     have q438 := Oom.fuse_pos _ _ _ _ _ _ q436 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q437
                                     have q439 := Oom.fuse_neg _ _ _ _ _ _ q433 rfl rfl rfl false false q438
                                     have q440 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q429 q439)
                                     have q441 := Oom.fuse_cancel _ _ _ _ _ _ q434 q422 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q442 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q443 := Oom.fuse_pos _ _ _ _ _ _ q442 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q440
                                     have q444 := Oom.fuse_neg _ _ _ _ _ _ q425 rfl rfl rfl false false q443
                                     have q445 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q414 (Oom.dot (Int.negSucc 999999999999999999) q422 Oom.dotZ)))) _
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q444
                                     have q446 := Oom.fuse_cancel _ _ _ _ _ _ q99 q26 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                     have q447 := Oom.fuse_cancel _ _ _ _ _ _ q446 q414 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q448 := Oom.fuse_both _ _ _ _ _ _ q447 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q449 := Oom.fuse_pos _ _ _ _ _ _ q448 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q445)
                                     have q450 := Oom.fuse_neg _ _ _ _ _ _ q420 rfl rfl rfl false false q449
                                     have q451 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q416 q450)
                                     have q452 := Oom.fuse_cancel _ _ _ _ _ _ q446 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q454 := Oom.fuse_pos _ _ _ _ _ _ q453 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q451
                                     have q455 := Oom.fuse_neg _ _ _ _ _ _ q412 rfl rfl rfl false false q454
                                     have q456 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q406 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q455
                                     have q457 := Oom.fuse_cancel _ _ _ _ _ _ q99 q26 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                     have q458 := Oom.fuse_cancel _ _ _ _ _ _ q457 q406 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q459 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q460 := Oom.fuse_pos _ _ _ _ _ _ q459 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q456)
                                     have q461 := Oom.fuse_left _ _ _ _ _ _ q400 q406 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q462 := Oom.fuse_cancel _ _ _ _ _ _ q461 q405 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q463 := Oom.fuse_both _ _ _ _ _ _ q462 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q464 := Oom.fuse_neg _ _ _ _ _ _ q463 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q460
                                     have q465 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q408 q464)
                                     have q466 := Oom.fuse_cancel _ _ _ _ _ _ q457 q405 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q467 := Oom.fuse_both _ _ _ _ _ _ q466 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q468 := Oom.fuse_pos _ _ _ _ _ _ q467 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q465
                                     have q469 := Oom.fuse_left _ _ _ _ _ _ q400 q405 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q470 := Oom.fuse_cancel _ _ _ _ _ _ q469 q397 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q471 := Oom.fuse_both _ _ _ _ _ _ q470 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q472 := Oom.fuse_neg _ _ _ _ _ _ q471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q468
                                     have q473 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q397 (Oom.dot (Int.negSucc 0) q405 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                       (2 ^ c.dT))) q472
                                     have q474 := Oom.fuse_cancel _ _ _ _ _ _ q457 q397 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q475 := Oom.fuse_both _ _ _ _ _ _ q474 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q476 := Oom.fuse_pos _ _ _ _ _ _ q475 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q473)
                                     have q477 := Oom.fuse_neg _ _ _ _ _ _ q403 rfl rfl rfl false false q476
                                     let q479 := 2 ^ c.h
                                     let q480 := Oom.L q479
                                     let q481 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q480 q29)
                                     let q483 := Oom.dot (Int.negSucc 0) q480 Oom.dotZ
                                     let q484 := Oom.dot (Int.negSucc 0) Oom.dotU q483
                                     let q485 := Oom.dot (Int.ofNat 1) q178 (Oom.dot (Int.negSucc 9999999999999999999999) q26 Oom.dotZ)
                                     have q496 := Oom.fuse_right _ _ _ _ _ _ q99 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                     have q497 := Oom.fuse_cancel _ _ _ _ _ _ q496 q480 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q498 := Oom.fuse_both _ _ _ _ _ _ q497 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q500 := Oom.fuse_both _ _ _ _ _ _ q99 q26 (Int.negSucc 9999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) rfl
                                     have q501 := Oom.fuse_left _ _ _ _ _ _ q500 q178 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q502 := Oom.fuse_cancel _ _ _ _ _ _ q501 q480 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q503 := Oom.fuse_both _ _ _ _ _ _ q502 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q505 := Oom.fuse_left _ _ _ _ _ _ q501 q363 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q506 := Oom.fuse_cancel _ _ _ _ _ _ q505 q480 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q507 := Oom.fuse_both _ _ _ _ _ _ q506 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q509 := Oom.fuse_both _ _ _ _ _ _ q203 q26 (Int.negSucc 9999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) rfl
                                     have q510 := Oom.fuse_left _ _ _ _ _ _ q509 q178 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q511 := Oom.fuse_left _ _ _ _ _ _ q510 q288 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q512 := Oom.fuse_left _ _ _ _ _ _ q511 q363 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q513 := Oom.fuse_cancel _ _ _ _ _ _ q512 q480 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q514 := Oom.fuse_both _ _ _ _ _ _ q513 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q518 := fun (q478 : Oom.Miss false q481 → False) (q482 : Oom.Miss false q484 → Oom.Miss false q31 → Oom.Miss false q242 → Oom.Miss false q367 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                                       (Oom.dot (Int.negSucc 0) q480 q485)) → Oom.Miss false q292 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q480 (Oom.dot (Int.negSucc 0) q363 q485))) → Oom.Miss false
                                       (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q480 (Oom.dot (Int.negSucc 0) q363 (Oom.dot (Int.negSucc 0) q288 (Oom.dot (Int.ofNat 1) q178 (Oom.dot
                                       (Int.negSucc 9999999999999999999999) q26 q4)))))) → False) (q486 : Oom.Miss false q30) (q487 : Oom.Miss false q31) (q488 : Oom.Miss false q242) (q489 : Oom.Miss false q367) (q490 : Oom.Miss false q182)
                                       (q491 : Oom.Miss false q292) (q492 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q363 q181))) (q493 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 0) q363 (Oom.dot (Int.negSucc 0) q288 (Oom.dot (Int.ofNat 1) q178 (Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q26 q4)))))) =>
                                       have q516 := (fun (q495 : Oom.Holds false q481) => have q499 := (Oom.fuse_pos _ _ _ _ _ _ q498 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q486 q495 :);
                                       have q504 := (Oom.fuse_pos _ _ _ _ _ _ q503 rfl rfl rfl false _ q490 q495 :); have q508 := (Oom.fuse_pos _ _ _ _ _ _ q507 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                       (@Eq.refl Bool true) false _ q492 q495 :); have q515 := (Oom.fuse_pos _ _ _ _ _ _ q514 rfl rfl rfl false _ q493 q495 :); (q482 q499 q487 q488 q489 q504 q491 q508 q515 :) :);
                                       (Oom.pivot _ _ (fun (q494 : Oom.Miss false q481) => q478 q494) q516 :)
                                     have q519 := Oom.fuse_right _ _ _ _ _ _ q81 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                                     have q520 := Oom.fuse_left _ _ _ _ _ _ q519 (Oom.V c.h) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q521 := Oom.fuse_cancel _ _ _ _ _ _ q520 q480 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q522 := Oom.fuse_both _ _ _ _ _ _ q521 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     let q524 := Oom.V (shield 1000000000000000000 * c.dT)
                                     have q526 := fun (q523 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.h) (Oom.dot (Int.negSucc 0) q524 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.h_lower c)
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q524 _ _ _ rfl) q523)
                                     have q527 := Oom.fuse_right _ _ _ _ _ _ q86 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                     have q528 := Oom.fuse_left _ _ _ _ _ _ q527 q405 (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                     have q529 := Oom.fuse_cancel _ _ _ _ _ _ q528 q524 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q530 := Oom.fuse_both _ _ _ _ _ _ q529 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q531 := Oom.fuse_neg _ _ _ _ _ _ q530 rfl rfl rfl false false q468
                                     have q532 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q524 (Oom.dot (Int.negSucc 999999999999999999) q405 Oom.dotZ)))) _
                                       (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q531
                                     have q533 := Oom.fuse_cancel _ _ _ _ _ _ q99 q26 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                     have q534 := Oom.fuse_cancel _ _ _ _ _ _ q533 q524 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q535 := Oom.fuse_both _ _ _ _ _ _ q534 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q536 := Oom.fuse_pos _ _ _ _ _ _ q535 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q532)
                                     have q537 := Oom.fuse_left _ _ _ _ _ _ q519 q524 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q538 := Oom.fuse_cancel _ _ _ _ _ _ q537 (Oom.V c.h) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q539 := Oom.fuse_both _ _ _ _ _ _ q538 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q540 := Oom.fuse_neg _ _ _ _ _ _ q539 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q536
                                     have q541 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q526 q540)
                                     have q542 := Oom.fuse_cancel _ _ _ _ _ _ q533 (Oom.V c.h) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q543 := Oom.fuse_both _ _ _ _ _ _ q542 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q544 := Oom.fuse_pos _ _ _ _ _ _ q543 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q541
                                     have q545 := Oom.fuse_neg _ _ _ _ _ _ q522 rfl rfl rfl false false q544
                                     have q546 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q480 (Oom.dot (Int.negSucc 0) (Oom.V c.h) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _
                                       (@Eq.refl ℕ q479)) q545
                                     let q548 := Oom.L (2 ^ c.dp)
                                     let q549 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q548 (Oom.dot (Int.negSucc 999999999999999999) q26 Oom.dotZ))
                                     let q551 := Oom.dot (Int.ofNat 1) q178 Oom.dotZ
                                     let q552 := Oom.dot (Int.negSucc 0) q480 q551
                                     let q553 := Oom.dot (Int.negSucc 0) q363 q551
                                     let q554 := Oom.dot (Int.negSucc 0) q480 q553
                                     let q555 := Oom.dot (Int.negSucc 0) q363 (Oom.dot (Int.negSucc 0) q288 (Oom.dot (Int.ofNat 1) q178 q4))
                                     let q556 := Oom.dot (Int.negSucc 0) q480 q555
                                     have q567 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                                     have q568 := Oom.fuse_right _ _ _ _ _ _ q567 q26 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                                     have q569 := Oom.fuse_cancel _ _ _ _ _ _ q568 q548 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                     have q570 := Oom.fuse_both _ _ _ _ _ _ q569 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q572 := Oom.fuse_left _ _ _ _ _ _ q568 q178 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q573 := Oom.fuse_left _ _ _ _ _ _ q572 q480 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q574 := Oom.fuse_cancel _ _ _ _ _ _ q573 q548 (Int.negSucc 9999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q575 := Oom.fuse_both _ _ _ _ _ _ q574 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q577 := Oom.fuse_left _ _ _ _ _ _ q572 q363 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q578 := Oom.fuse_left _ _ _ _ _ _ q577 q480 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q579 := Oom.fuse_cancel _ _ _ _ _ _ q578 q548 (Int.negSucc 9999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q580 := Oom.fuse_both _ _ _ _ _ _ q579 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q582 := Oom.fuse_left _ _ _ _ _ _ q567 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q583 := Oom.fuse_right _ _ _ _ _ _ q582 q26 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                                     have q584 := Oom.fuse_left _ _ _ _ _ _ q583 q178 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q585 := Oom.fuse_left _ _ _ _ _ _ q584 q288 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q586 := Oom.fuse_left _ _ _ _ _ _ q585 q363 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q587 := Oom.fuse_left _ _ _ _ _ _ q586 q480 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q588 := Oom.fuse_cancel _ _ _ _ _ _ q587 q548 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                     have q589 := Oom.fuse_both _ _ _ _ _ _ q588 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q593 := fun (q547 : Oom.Miss false q549 → False) (q550 : Oom.Miss false q484 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 9999) q548 Oom.dotZ)) → Oom.Miss false q242 → Oom.Miss false q367 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 9999) q548 q552)) → Oom.Miss false q292 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 9999) q548 q554)) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 9999) q548 q556)) → False) (q557 : Oom.Miss false q484) (q558 : Oom.Miss false q31) (q559 : Oom.Miss false q242) (q560 : Oom.Miss false q367) (q561 : Oom.Miss false (Oom.dot
                                       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q480 q485))) (q562 : Oom.Miss false q292) (q563 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q480 (Oom.dot
                                       (Int.negSucc 0) q363 q485)))) (q564 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q480 (Oom.dot (Int.negSucc 0) q363 (Oom.dot (Int.negSucc 0) q288 (Oom.dot
                                       (Int.ofNat 1) q178 (Oom.dot (Int.negSucc 9999999999999999999999) q26 q4))))))) => have q591 := (fun (q566 : Oom.Holds false q549) =>
                                       have q571 := (Oom.fuse_pos _ _ _ _ _ _ q570 rfl rfl rfl false _ q558 q566 :); have q576 := (Oom.fuse_pos _ _ _ _ _ _ q575 rfl rfl rfl false _ q561 q566 :);
                                       have q581 := (Oom.fuse_pos _ _ _ _ _ _ q580 rfl rfl rfl false _ q563 q566 :); have q590 := (Oom.fuse_pos _ _ _ _ _ _ q589 rfl rfl rfl false _ q564 q566 :);
                                       (q550 q557 q571 q559 q560 q576 q562 q581 q590 :) :); (Oom.pivot _ _ (fun (q565 : Oom.Miss false q549) => q547 q565) q591 :)
                                     have q594 := Oom.fuse_left _ _ _ _ _ _ q430 q422 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q595 := Oom.fuse_cancel _ _ _ _ _ _ q594 q548 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q596 := Oom.fuse_both _ _ _ _ _ _ q595 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q597 := Oom.fuse_neg _ _ _ _ _ _ q596 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q443
                                     have q598 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q548 (Oom.dot (Int.negSucc 0) q422 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                       (2 ^ c.dp))) q597
                                     let q600 := Oom.L c.p
                                     let q601 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q600 (Oom.dot (Int.negSucc 0) q548 Oom.dotZ))
                                     have q613 := Oom.fuse_right _ _ _ _ _ _ q567 q548 (Int.negSucc 0) (Int.negSucc 9999) rfl
                                     have q614 := Oom.fuse_cancel _ _ _ _ _ _ q613 q600 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                     have q615 := Oom.fuse_both _ _ _ _ _ _ q614 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q617 := Oom.fuse_left _ _ _ _ _ _ q567 q178 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q618 := Oom.fuse_left _ _ _ _ _ _ q617 q480 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q619 := Oom.fuse_right _ _ _ _ _ _ q618 q548 (Int.negSucc 0) (Int.negSucc 9999) rfl
                                     have q620 := Oom.fuse_cancel _ _ _ _ _ _ q619 q600 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                     have q621 := Oom.fuse_both _ _ _ _ _ _ q620 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q623 := Oom.fuse_left _ _ _ _ _ _ q617 q363 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q624 := Oom.fuse_left _ _ _ _ _ _ q623 q480 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q625 := Oom.fuse_right _ _ _ _ _ _ q624 q548 (Int.negSucc 0) (Int.negSucc 9999) rfl
                                     have q626 := Oom.fuse_cancel _ _ _ _ _ _ q625 q600 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                     have q627 := Oom.fuse_both _ _ _ _ _ _ q626 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q629 := Oom.fuse_left _ _ _ _ _ _ q582 q178 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q630 := Oom.fuse_left _ _ _ _ _ _ q629 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q631 := Oom.fuse_left _ _ _ _ _ _ q630 q363 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q632 := Oom.fuse_left _ _ _ _ _ _ q631 q480 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q633 := Oom.fuse_right _ _ _ _ _ _ q632 q548 (Int.negSucc 0) (Int.negSucc 9999) rfl
                                     have q634 := Oom.fuse_cancel _ _ _ _ _ _ q633 q600 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                     have q635 := Oom.fuse_both _ _ _ _ _ _ q634 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q639 := fun (q599 : Oom.Miss false q601 → False) (q602 : Oom.Miss false q484 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 9999) q600 Oom.dotZ)) → Oom.Miss false q242 → Oom.Miss false q367 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 9999) q600 q552)) → Oom.Miss false q292 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 9999) q600 q554)) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 9999) q600 q556)) → False) (q603 : Oom.Miss false q484) (q604 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 9999) q548 Oom.dotZ))) (q605 : Oom.Miss false q242)
                                       (q606 : Oom.Miss false q367) (q607 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 9999) q548 q552))) (q608 : Oom.Miss false q292) (q609 : Oom.Miss false (Oom.dot
                                       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 9999) q548 q554))) (q610 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 9999) q548 q556))) => have q637 := (fun
                                       (q612 : Oom.Holds false q601) => have q616 := (Oom.fuse_pos _ _ _ _ _ _ q615 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q604 q612 :);
                                       have q622 := (Oom.fuse_pos _ _ _ _ _ _ q621 rfl rfl rfl false _ q607 q612 :); have q628 := (Oom.fuse_pos _ _ _ _ _ _ q627 rfl rfl rfl false _ q609 q612 :);
                                       have q636 := (Oom.fuse_pos _ _ _ _ _ _ q635 rfl rfl rfl false _ q610 q612 :); (q602 q603 q616 q605 q606 q622 q608 q628 q636 :) :); (Oom.pivot _ _ (fun (q611 : Oom.Miss false q601) => q599 q611) q637 :)
                                     have q642 := fun (q640 : Oom.Miss false q601) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q548 q600 _ _ rfl) q640)
                                     let q644 := Oom.L (c.p ^ shield 10000)
                                     let q645 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q644 (Oom.dot (Int.negSucc 9999) q600 Oom.dotZ))
                                     let q647 := Oom.dot (Int.negSucc 0) q644 Oom.dotZ
                                     have q658 := Oom.fuse_right _ _ _ _ _ _ q99 q600 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                     have q659 := Oom.fuse_cancel _ _ _ _ _ _ q658 q644 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q660 := Oom.fuse_both _ _ _ _ _ _ q659 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q662 := Oom.fuse_left _ _ _ _ _ _ q99 q178 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q663 := Oom.fuse_left _ _ _ _ _ _ q662 q480 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q664 := Oom.fuse_right _ _ _ _ _ _ q663 q600 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                     have q665 := Oom.fuse_cancel _ _ _ _ _ _ q664 q644 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q666 := Oom.fuse_both _ _ _ _ _ _ q665 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q668 := Oom.fuse_left _ _ _ _ _ _ q662 q363 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q669 := Oom.fuse_left _ _ _ _ _ _ q668 q480 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q670 := Oom.fuse_right _ _ _ _ _ _ q669 q600 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                     have q671 := Oom.fuse_cancel _ _ _ _ _ _ q670 q644 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q672 := Oom.fuse_both _ _ _ _ _ _ q671 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q674 := Oom.fuse_left _ _ _ _ _ _ q203 q178 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q675 := Oom.fuse_left _ _ _ _ _ _ q674 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q676 := Oom.fuse_left _ _ _ _ _ _ q675 q363 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q677 := Oom.fuse_left _ _ _ _ _ _ q676 q480 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q678 := Oom.fuse_right _ _ _ _ _ _ q677 q600 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                     have q679 := Oom.fuse_cancel _ _ _ _ _ _ q678 q644 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q680 := Oom.fuse_both _ _ _ _ _ _ q679 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q684 := fun (q643 : Oom.Miss false q645 → False) (q646 : Oom.Miss false q484 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q647) → Oom.Miss false q242 → Oom.Miss false q367 → Oom.Miss false
                                       (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q644 q552)) → Oom.Miss false q292 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q644 q554)) → Oom.Miss false
                                       (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q644 q556)) → False) (q648 : Oom.Miss false q484) (q649 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 9999) q600 Oom.dotZ))) (q650 : Oom.Miss false q242) (q651 : Oom.Miss false q367) (q652 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 9999) q600 q552)))
                                       (q653 : Oom.Miss false q292) (q654 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 9999) q600 q554))) (q655 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 9999) q600 q556))) => have q682 := (fun (q657 : Oom.Holds false q645) => have q661 := (Oom.fuse_pos _ _ _ _ _ _ q660 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                       (@Eq.refl Bool true) false _ q649 q657 :); have q667 := (Oom.fuse_pos _ _ _ _ _ _ q666 rfl rfl rfl false _ q652 q657 :); have q673 := (Oom.fuse_pos _ _ _ _ _ _ q672 rfl rfl rfl false _ q654 q657 :);
                                       have q681 := (Oom.fuse_pos _ _ _ _ _ _ q680 rfl rfl rfl false _ q655 q657 :); (q646 q648 q661 q650 q651 q667 q653 q673 q681 :) :); (Oom.pivot _ _ (fun (q656 : Oom.Miss false q645) => q643 q656) q682 :)
                                     have q685 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                     let q687 := Oom.L c.h
                                     let q688 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q687 q647)
                                     let q690 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q687 Oom.dotZ)
                                     have q701 := Oom.fuse_right _ _ _ _ _ _ q99 q644 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q702 := Oom.fuse_cancel _ _ _ _ _ _ q701 q687 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q703 := Oom.fuse_both _ _ _ _ _ _ q702 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q705 := Oom.fuse_right _ _ _ _ _ _ q663 q644 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q706 := Oom.fuse_cancel _ _ _ _ _ _ q705 q687 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q707 := Oom.fuse_both _ _ _ _ _ _ q706 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q709 := Oom.fuse_right _ _ _ _ _ _ q669 q644 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q710 := Oom.fuse_cancel _ _ _ _ _ _ q709 q687 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q711 := Oom.fuse_both _ _ _ _ _ _ q710 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q713 := Oom.fuse_right _ _ _ _ _ _ q677 q644 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q714 := Oom.fuse_cancel _ _ _ _ _ _ q713 q687 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q715 := Oom.fuse_both _ _ _ _ _ _ q714 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q719 := fun (q686 : Oom.Miss false q688 → False) (q689 : Oom.Miss false q484 → Oom.Miss false q690 → Oom.Miss false q242 → Oom.Miss false q367 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                                       (Oom.dot (Int.negSucc 0) q687 q552)) → Oom.Miss false q292 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q687 q554)) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                                       (Oom.dot (Int.negSucc 0) q687 q556)) → False) (q691 : Oom.Miss false q484) (q692 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q647)) (q693 : Oom.Miss false q242) (q694 : Oom.Miss false q367)
                                       (q695 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q644 q552))) (q696 : Oom.Miss false q292) (q697 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 0) q644 q554))) (q698 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q644 q556))) => have q717 := (fun (q700 : Oom.Holds false q688) =>
                                       have q704 := (Oom.fuse_pos _ _ _ _ _ _ q703 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q692 q700 :); have q708 := (Oom.fuse_pos _ _ _ _ _ _ q707 (@Eq.refl Bool true)
                                       (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q695 q700 :); have q712 := (Oom.fuse_pos _ _ _ _ _ _ q711 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q697 q700 :);
                                       have q716 := (Oom.fuse_pos _ _ _ _ _ _ q715 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q698 q700 :); (q689 q691 q704 q693 q694 q708 q696 q712 q716 :) :);
                                       (Oom.pivot _ _ (fun (q699 : Oom.Miss false q688) => q686 q699) q717 :)
                                     have q722 := fun (q720 : Oom.Miss false q688) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.h_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q644 q687 _ q647 rfl) q720)
                                     let q724 := Oom.L (q479 * c.h)
                                     let q725 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q724 (Oom.dot (Int.negSucc 0) q687 q483))
                                     let q727 := Oom.dot (Int.negSucc 0) q724 q551
                                     have q739 := Oom.fuse_right _ _ _ _ _ _ q662 q480 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q740 := Oom.fuse_right _ _ _ _ _ _ q739 q687 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q741 := Oom.fuse_cancel _ _ _ _ _ _ q740 q724 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q742 := Oom.fuse_both _ _ _ _ _ _ q741 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q744 := Oom.fuse_right _ _ _ _ _ _ q668 q480 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q745 := Oom.fuse_right _ _ _ _ _ _ q744 q687 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q746 := Oom.fuse_cancel _ _ _ _ _ _ q745 q724 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q747 := Oom.fuse_both _ _ _ _ _ _ q746 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q749 := Oom.fuse_right _ _ _ _ _ _ q676 q480 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q750 := Oom.fuse_right _ _ _ _ _ _ q749 q687 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q751 := Oom.fuse_cancel _ _ _ _ _ _ q750 q724 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q752 := Oom.fuse_both _ _ _ _ _ _ q751 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q755 := fun (q723 : Oom.Miss false q725 → Oom.Miss false q484 → Oom.Miss false q690 → False) (q726 : Oom.Miss false q242 → Oom.Miss false q367 → Oom.Miss false (Oom.dot
                                       (Int.negSucc 0) Oom.dotU q727) → Oom.Miss false q292 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q724 q553)) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 0) q724 q555)) → False) (q728 : Oom.Miss false q484) (q729 : Oom.Miss false q690) (q730 : Oom.Miss false q242) (q731 : Oom.Miss false q367) (q732 : Oom.Miss false (Oom.dot
                                       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q687 q552))) (q733 : Oom.Miss false q292) (q734 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q687 q554)))
                                       (q735 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q687 q556))) => have q737 := (fun (q736 : Oom.Miss false q725) => q723 q736 q728 q729 :); have q754 := (fun
                                       (q738 : Oom.Holds false q725) => have q743 := (Oom.fuse_pos _ _ _ _ _ _ q742 rfl rfl rfl false _ q732 q738 :); have q748 := (Oom.fuse_pos _ _ _ _ _ _ q747 rfl rfl rfl false _ q734 q738 :);
                                       have q753 := (Oom.fuse_pos _ _ _ _ _ _ q752 rfl rfl rfl false _ q735 q738 :); (q726 q730 q731 q743 q733 q748 q753 :) :); (Oom.pivot _ _ q737 q754 :)
                                     have q760 := fun (q756 : Oom.Miss false q725) (q757 : Oom.Miss false q484) (q758 : Oom.Miss false q690) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q724 _ _ _
                                       (@Oom.Order.step _ _ q480 q687 _ q483 rfl) rfl) q756) q757 q758
                                     let q762 := Oom.L (q479 * c.h / c.s ^ 4)
                                     let q763 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q762 q727)
                                     let q765 := Oom.dot (Int.negSucc 0) q762 Oom.dotZ
                                     let q766 := Oom.dot (Int.negSucc 0) q288 q4
                                     let q767 := Oom.dot (Int.negSucc 0) q363 q766
                                     have q777 := Oom.fuse_right _ _ _ _ _ _ q99 q178 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q778 := Oom.fuse_right _ _ _ _ _ _ q777 q724 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q779 := Oom.fuse_cancel _ _ _ _ _ _ q778 q762 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q780 := Oom.fuse_both _ _ _ _ _ _ q779 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q782 := Oom.fuse_left _ _ _ _ _ _ q777 q363 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q783 := Oom.fuse_right _ _ _ _ _ _ q782 q724 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q784 := Oom.fuse_cancel _ _ _ _ _ _ q783 q762 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q785 := Oom.fuse_both _ _ _ _ _ _ q784 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q787 := Oom.fuse_right _ _ _ _ _ _ q203 q178 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q788 := Oom.fuse_left _ _ _ _ _ _ q787 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q789 := Oom.fuse_left _ _ _ _ _ _ q788 q363 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q790 := Oom.fuse_right _ _ _ _ _ _ q789 q724 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q791 := Oom.fuse_cancel _ _ _ _ _ _ q790 q762 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q792 := Oom.fuse_both _ _ _ _ _ _ q791 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q795 := fun (q761 : Oom.Miss false q763 → Oom.Miss false q242 → False) (q764 : Oom.Miss false q367 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q765) → Oom.Miss false q292 → Oom.Miss false
                                       (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q762 q366)) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q762 q767)) → False) (q768 : Oom.Miss false q242)
                                       (q769 : Oom.Miss false q367) (q770 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q727)) (q771 : Oom.Miss false q292) (q772 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 0) q724 q553))) (q773 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q724 q555))) => have q775 := (fun (q774 : Oom.Miss false q763) => q761 q774 q768 :);
                                       have q794 := (fun (q776 : Oom.Holds false q763) => have q781 := (Oom.fuse_pos _ _ _ _ _ _ q780 rfl rfl rfl false _ q770 q776 :);
                                       have q786 := (Oom.fuse_pos _ _ _ _ _ _ q785 rfl rfl rfl false _ q772 q776 :); have q793 := (Oom.fuse_pos _ _ _ _ _ _ q792 rfl rfl rfl false _ q773 q776 :); (q764 q769 q781 q771 q786 q793 :) :);
                                       (Oom.pivot _ _ q775 q794 :)
                                     have q796 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                     have q797 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q796)
                                     have q798 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q797)
                                     have q799 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q796)
                                     have q800 := Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul (Binary.pow c.h q796) q798) (Binary.pow 4 q799)
                                     let q802 := Oom.L c.P
                                     let q803 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q802 q765)
                                     let q805 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q802 Oom.dotZ)
                                     let q806 := Oom.dot (Int.negSucc 0) q802 q366
                                     have q814 := Oom.fuse_right _ _ _ _ _ _ q99 q762 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q815 := Oom.fuse_cancel _ _ _ _ _ _ q814 q802 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q816 := Oom.fuse_both _ _ _ _ _ _ q815 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q818 := Oom.fuse_left _ _ _ _ _ _ q99 q363 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q819 := Oom.fuse_right _ _ _ _ _ _ q818 q762 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q820 := Oom.fuse_cancel _ _ _ _ _ _ q819 q802 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q821 := Oom.fuse_both _ _ _ _ _ _ q820 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q823 := Oom.fuse_left _ _ _ _ _ _ q203 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q824 := Oom.fuse_left _ _ _ _ _ _ q823 q363 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q825 := Oom.fuse_right _ _ _ _ _ _ q824 q762 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q826 := Oom.fuse_cancel _ _ _ _ _ _ q825 q802 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q827 := Oom.fuse_both _ _ _ _ _ _ q826 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q831 := fun (q801 : Oom.Miss false q803 → False) (q804 : Oom.Miss false q367 → Oom.Miss false q805 → Oom.Miss false q292 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q806) → Oom.Miss false
                                       (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q802 q767)) → False) (q807 : Oom.Miss false q367) (q808 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q765)) (q809 : Oom.Miss false q292)
                                       (q810 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q762 q366))) (q811 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q762 q767))) =>
                                       have q829 := (fun (q813 : Oom.Holds false q803) => have q817 := (Oom.fuse_pos _ _ _ _ _ _ q816 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q808 q813 :);
                                       have q822 := (Oom.fuse_pos _ _ _ _ _ _ q821 rfl rfl rfl false _ q810 q813 :); have q828 := (Oom.fuse_pos _ _ _ _ _ _ q827 rfl rfl rfl false _ q811 q813 :); (q804 q807 q817 q809 q822 q828 :) :);
                                       (Oom.pivot _ _ (fun (q812 : Oom.Miss false q803) => q801 q812) q829 :)
                                     have q834 := fun (q832 : Oom.Miss false q803) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@Scale.P_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q762 q802 _ q765 rfl) q832)
                                     let q836 := Oom.L (c.T * c.P)
                                     let q837 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q836 q806)
                                     let q839 := Oom.dot (Int.negSucc 0) q836 Oom.dotZ
                                     have q848 := Oom.fuse_right _ _ _ _ _ _ q99 q363 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q849 := Oom.fuse_right _ _ _ _ _ _ q848 q802 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q850 := Oom.fuse_cancel _ _ _ _ _ _ q849 q836 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q851 := Oom.fuse_both _ _ _ _ _ _ q850 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q853 := Oom.fuse_right _ _ _ _ _ _ q823 q363 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q854 := Oom.fuse_right _ _ _ _ _ _ q853 q802 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q855 := Oom.fuse_cancel _ _ _ _ _ _ q854 q836 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q856 := Oom.fuse_both _ _ _ _ _ _ q855 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q859 := fun (q835 : Oom.Miss false q837 → Oom.Miss false q367 → Oom.Miss false q805 → False) (q838 : Oom.Miss false q292 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q839) → Oom.Miss false
                                       (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q836 q766)) → False) (q840 : Oom.Miss false q367) (q841 : Oom.Miss false q805) (q842 : Oom.Miss false q292) (q843 : Oom.Miss false (Oom.dot
                                       (Int.negSucc 0) Oom.dotU q806)) (q844 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q802 q767))) => have q846 := (fun (q845 : Oom.Miss false q837) => q835 q845 q840 q841 :);
                                       have q858 := (fun (q847 : Oom.Holds false q837) => have q852 := (Oom.fuse_pos _ _ _ _ _ _ q851 rfl rfl rfl false _ q843 q847 :);
                                       have q857 := (Oom.fuse_pos _ _ _ _ _ _ q856 rfl rfl rfl false _ q844 q847 :); (q838 q842 q852 q857 :) :); (Oom.pivot _ _ q846 q858 :)
                                     have q864 := fun (q860 : Oom.Miss false q837) (q861 : Oom.Miss false q367) (q862 : Oom.Miss false q805) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q836 _ q806 _
                                       (@Oom.Order.step _ _ q363 q802 _ q366 rfl) rfl) q860) q861 q862
                                     let q866 := Oom.L c.E
                                     let q867 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q866 q839)
                                     let q869 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q866 Oom.dotZ)
                                     have q875 := Oom.fuse_right _ _ _ _ _ _ q99 q836 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q876 := Oom.fuse_cancel _ _ _ _ _ _ q875 q866 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q877 := Oom.fuse_both _ _ _ _ _ _ q876 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q879 := Oom.fuse_right _ _ _ _ _ _ q823 q836 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q880 := Oom.fuse_cancel _ _ _ _ _ _ q879 q866 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q881 := Oom.fuse_both _ _ _ _ _ _ q880 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q885 := fun (q865 : Oom.Miss false q867 → False) (q868 : Oom.Miss false q292 → Oom.Miss false q869 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q866 q766)) → False)
                                       (q870 : Oom.Miss false q292) (q871 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q839)) (q872 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q836 q766))) =>
                                       have q883 := (fun (q874 : Oom.Holds false q867) => have q878 := (Oom.fuse_pos _ _ _ _ _ _ q877 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q871 q874 :);
                                       have q882 := (Oom.fuse_pos _ _ _ _ _ _ q881 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q872 q874 :); (q868 q870 q878 q882 :) :);
                                       (Oom.pivot _ _ (fun (q873 : Oom.Miss false q867) => q865 q873) q883 :)
                                     have q888 := fun (q886 : Oom.Miss false q867) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.E_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q836 q866 _ q839 rfl) q886)
                                     let q890 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2) (Oom.dot (Int.negSucc 0) q866 q291))
                                     have q898 := Oom.fuse_right _ _ _ _ _ _ q203 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q899 := Oom.fuse_right _ _ _ _ _ _ q898 q866 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q900 := Oom.fuse_cancel _ _ _ _ _ _ q899 (Oom.L q2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q901 := Oom.fuse_both _ _ _ _ _ _ q900 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q904 := fun (q889 : Oom.Miss false q890 → Oom.Miss false q292 → Oom.Miss false q869 → False) (q891 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2) q4)) → False)
                                       (q892 : Oom.Miss false q292) (q893 : Oom.Miss false q869) (q894 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q866 q766))) => have q896 := (fun
                                       (q895 : Oom.Miss false q890) => q889 q895 q892 q893 :); have q903 := (fun (q897 : Oom.Holds false q890) => have q902 := (Oom.fuse_pos _ _ _ _ _ _ q901 rfl rfl rfl false _ q894 q897 :);
                                       (q891 q902 :) :); (Oom.pivot _ _ q896 q903 :)
                                     have q909 := fun (q905 : Oom.Miss false q890) (q906 : Oom.Miss false q292) (q907 : Oom.Miss false q869) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _
                                       (@Oom.Order.step _ _ q288 q866 _ q291 rfl) rfl) q905) q906 q907
                                     have q926 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999999999999999999999999999999999999999996) (Int.ofNat 1)
                                     have q927 := Oom.fuse_left _ _ _ _ _ _ q926 (Oom.L n) (Int.negSucc 9999) (Int.negSucc 9999) (@Eq.refl ℤ (Int.negSucc 9999))
                                     have q928 := Oom.fuse_cancel _ _ _ _ _ _ q927 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q929 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q930 := Oom.fuse_both _ _ _ _ _ _ q928 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q929
                                     have q933 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999999999999999999999999999999999999999996) (Int.ofNat 1)
                                     have q934 := Oom.fuse_left _ _ _ _ _ _ q933 (Oom.L n) (Int.negSucc 9999) (Int.negSucc 9999) (@Eq.refl ℤ (Int.negSucc 9999))
                                     have q935 := Oom.fuse_cancel _ _ _ _ _ _ q934 q26 (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q936 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                     have q937 := Oom.fuse_both _ _ _ _ _ _ q935 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q936
                                     have q940 := Oom.fuse_left _ _ _ _ _ _ q933 (Oom.L n) (Int.negSucc 9998) (Int.negSucc 9998) rfl
                                     have q941 := Oom.fuse_cancel _ _ _ _ _ _ q940 q26 (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q942 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999996000000000000000000000000000000000001000000000000000000000000000000000000000000000000000004)
                                     have q943 := Oom.fuse_both _ _ _ _ _ _ q941 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000000000004)
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999996000000000000000000000000000000000001000000000000000000000000000000000000000000000000000004) q942
                                     have q948 := fun (q920 : Oom.Miss false q27 → False) (q921 : Oom.Miss false q30 → Oom.Miss false q8 → Oom.Miss false q32 → Oom.Miss false q34 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999995) q26 q7)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999995) q26 q7)) → Oom.Miss false (Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000000004) Oom.dotU
                                       (Oom.dot (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999995) q26 q9)) → False) (q922 : Oom.Miss false q8) (q923 : Oom.Miss false (Oom.dot
                                       (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999996000000000000000000000000000000000001000000000000000000000000000000000000000000000000000004) Oom.dotU q9)) =>
                                       have q931 := (Oom.weaken false false
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                       (Int.negSucc 0) q7 rfl q922 :); have q938 := (Oom.weaken false false
                                       (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                       (Int.negSucc 0) q7 rfl q922 :); have q946 := (fun (q925 : Oom.Holds false q27) => have q932 := (Oom.fuse_pos _ _ _ _ _ _ q930 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                       (@Eq.refl Bool true) false _ q931 q925 :); have q939 := (Oom.fuse_pos _ _ _ _ _ _ q937 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q938 q925 :);
                                       have q944 := (Oom.fuse_pos _ _ _ _ _ _ q943 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q923 q925 :); (q921 (@Oom.fuse_pos _ _ _ q30 q27 _ q41 (@Eq.refl Bool true)
                                       (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q925) q922 (@Oom.fuse_pos _ _ _ q32 q27 _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _
                                       (Oom.miss_neg false (Int.negSucc 0) rfl) q925) (@Oom.fuse_pos _ _ _ q34 q27 _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false
                                       (Int.negSucc 0) rfl) q925) q932 q939 q944 :) :); (Oom.pivot _ _ (fun (q924 : Oom.Miss false q27) => q920 q924) q946 :)
                                     let q951 := Oom.dot (Int.ofNat 1) q178 (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q26 q7)
                                     let q952 := Oom.dot (Int.negSucc 0) Oom.dotU q951
                                     let q953 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.ofNat 1) q178 (Oom.dot (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999999) q26 q7))
                                     let q954 := Oom.dot (Int.ofNat 1) q178 (Oom.dot (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999999) q26 q9)
                                     let q955 := Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000000004) Oom.dotU q954
                                     have q965 := Oom.fuse_left _ _ _ _ _ _ q99 (Oom.L n) (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                     have q966 := Oom.fuse_both _ _ _ _ _ _ q965 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 4)
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999995) rfl
                                     have q967 := Oom.fuse_cancel _ _ _ _ _ _ q966 q178 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q968 := Oom.fuse_both _ _ _ _ _ _ q967 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q970 := Oom.fuse_both _ _ _ _ _ _ q965 q26 (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999999) (Int.ofNat 4)
                                       (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999995) rfl
                                     have q971 := Oom.fuse_cancel _ _ _ _ _ _ q970 q178 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q972 := Oom.fuse_both _ _ _ _ _ _ q971 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q974 := Oom.fuse_left _ _ _ _ _ _ q99 (Oom.L n) (Int.negSucc 9998) (Int.negSucc 9998) rfl
                                     have q975 := Oom.fuse_both _ _ _ _ _ _ q974 q26 (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999999) (Int.ofNat 4)
                                       (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999995) rfl
                                     have q976 := Oom.fuse_cancel _ _ _ _ _ _ q975 q178 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q977 := Oom.fuse_both _ _ _ _ _ _ q976 Oom.dotU (Int.negSucc 1000000000000000000000000000000000000000000000000000004) (Int.ofNat 0)
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000000004) q206
                                     have q981 := fun (q949 : Oom.Miss false q179 → False)
                                       (q950 : Oom.Miss false q30 → Oom.Miss false q8 → Oom.Miss false q32 → Oom.Miss false q34 → Oom.Miss false q952 → Oom.Miss false q953 → Oom.Miss false q955 → False) (q956 : Oom.Miss false q30)
                                       (q957 : Oom.Miss false q8) (q958 : Oom.Miss false q32) (q959 : Oom.Miss false q34) (q960 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999995) q26 q7))) (q961 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999995) q26 q7))) (q962 : Oom.Miss false (Oom.dot
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000000004) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999995) q26 q9))) =>
                                       have q979 := (fun (q964 : Oom.Holds false q179) => have q969 := (Oom.fuse_pos _ _ _ _ _ _ q968 rfl rfl rfl false _ q960 q964 :); have q973 := (Oom.fuse_pos _ _ _ _ _ _ q972 (@Eq.refl Bool true)
                                       (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q961 q964 :); have q978 := (Oom.fuse_pos _ _ _ _ _ _ q977 rfl rfl rfl false _ q962 q964 :); (q950 q956 q957 q958 q959 q969 q973 q978 :) :);
                                       (Oom.pivot _ _ (fun (q963 : Oom.Miss false q179) => q949 q963) q979 :)
                                     have q996 := fun (q982 : Oom.Miss false q245 → False)
                                       (q983 : Oom.Miss false q30 → Oom.Miss false q8 → Oom.Miss false q242 → Oom.Miss false q34 → Oom.Miss false q952 → Oom.Miss false q953 → Oom.Miss false q955 → False) (q984 : Oom.Miss false q30)
                                       (q985 : Oom.Miss false q8) (q986 : Oom.Miss false q32) (q987 : Oom.Miss false q34) (q988 : Oom.Miss false q952) (q989 : Oom.Miss false q953) (q990 : Oom.Miss false q955) => have q994 := (fun
                                       (q992 : Oom.Holds false q245) => have q993 := (Oom.fuse_pos _ _ _ _ _ _ q258 rfl rfl rfl false _ q986 q992 :); (q983 q984 q985 q993 q987 q988 q989 q990 :) :);
                                       (Oom.pivot _ _ (fun (q991 : Oom.Miss false q245) => q982 q991) q994 :)
                                     have q1008 := Oom.fuse_left _ _ _ _ _ _ q974 q26 (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999999) rfl
                                     have q1009 := Oom.fuse_left _ _ _ _ _ _ q1008 q178 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q1010 := Oom.fuse_cancel _ _ _ _ _ _ q1009 q288 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1011 := Oom.fuse_both _ _ _ _ _ _ q1010 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000000000000000000000000000000000000000000000000000004)
                                       (Int.negSucc 1000000000000000000000000000000000000000000000000000004) rfl
                                     have q1016 := fun (q997 : Oom.Miss false q289 → False)
                                       (q998 : Oom.Miss false q30 → Oom.Miss false q8 → Oom.Miss false q242 → Oom.Miss false q34 → Oom.Miss false q952 → Oom.Miss false q292 → Oom.Miss false q953 → Oom.Miss false (Oom.dot
                                       (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q288 q954)) → False) (q999 : Oom.Miss false q30) (q1000 : Oom.Miss false q8) (q1001 : Oom.Miss false q242) (q1002 : Oom.Miss false q34)
                                       (q1003 : Oom.Miss false q952) (q1004 : Oom.Miss false q953) (q1005 : Oom.Miss false q955) => have q1014 := (fun (q1007 : Oom.Holds false q289) =>
                                       have q1012 := (Oom.fuse_pos _ _ _ _ _ _ q1011 rfl rfl rfl false _ q1005 q1007 :); (q998 q999 q1000 q1001 q1002 q1003 (@Oom.fuse_pos _ _ _ q292 q289 _ q305 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                       (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1007) q1004 q1012 :) :); (Oom.pivot _ _ (fun (q1006 : Oom.Miss false q289) => q997 q1006) q1014 :)
                                     have q1030 := Oom.fuse_both _ _ _ _ _ _ q965 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999999) rfl
                                     have q1031 := Oom.fuse_left _ _ _ _ _ _ q1030 q178 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q1032 := Oom.fuse_cancel _ _ _ _ _ _ q1031 q363 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1033 := Oom.fuse_both _ _ _ _ _ _ q1032 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1035 := Oom.fuse_both _ _ _ _ _ _ q974 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 1000000000000000000999999999999999999999999999999999999999999999999999999) rfl
                                     have q1036 := Oom.fuse_left _ _ _ _ _ _ q1035 q178 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q1037 := Oom.fuse_left _ _ _ _ _ _ q1036 q288 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1038 := Oom.fuse_cancel _ _ _ _ _ _ q1037 q363 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1039 := Oom.fuse_both _ _ _ _ _ _ q1038 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q1044 := fun (q1017 : Oom.Miss false q364 → False)
                                       (q1018 : Oom.Miss false q30 → Oom.Miss false q8 → Oom.Miss false q242 → Oom.Miss false q367 → Oom.Miss false q952 → Oom.Miss false q292 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 0) q363 q951)) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q363 (Oom.dot (Int.negSucc 0) q288 (Oom.dot (Int.ofNat 1) q178 (Oom.dot
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q26 q9))))) → False) (q1019 : Oom.Miss false q30) (q1020 : Oom.Miss false q8) (q1021 : Oom.Miss false q242)
                                       (q1022 : Oom.Miss false q34) (q1023 : Oom.Miss false q952) (q1024 : Oom.Miss false q292) (q1025 : Oom.Miss false q953) (q1026 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 0) q288 q954))) => have q1042 := (fun (q1028 : Oom.Holds false q364) => have q1029 := (Oom.fuse_pos _ _ _ _ _ _ q380 rfl rfl rfl false _ q1022 q1028 :);
                                       have q1034 := (Oom.fuse_pos _ _ _ _ _ _ q1033 rfl rfl rfl false _ q1025 q1028 :); have q1040 := (Oom.fuse_pos _ _ _ _ _ _ q1039 rfl rfl rfl false _ q1026 q1028 :);
                                       (q1018 q1019 q1020 q1021 q1029 q1023 q1024 q1034 q1040 :) :); (Oom.pivot _ _ (fun (q1027 : Oom.Miss false q364) => q1017 q1027) q1042 :)
                                     let q1047 := Oom.dot (Int.ofNat 1) q178 q7
                                     have q1059 := Oom.fuse_right _ _ _ _ _ _ q965 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                     have q1060 := Oom.fuse_left _ _ _ _ _ _ q1059 q178 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q1061 := Oom.fuse_cancel _ _ _ _ _ _ q1060 q480 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1062 := Oom.fuse_both _ _ _ _ _ _ q1061 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q1064 := Oom.fuse_left _ _ _ _ _ _ q1060 q363 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1065 := Oom.fuse_cancel _ _ _ _ _ _ q1064 q480 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1066 := Oom.fuse_both _ _ _ _ _ _ q1065 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1068 := Oom.fuse_right _ _ _ _ _ _ q974 q26 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                       (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                     have q1069 := Oom.fuse_left _ _ _ _ _ _ q1068 q178 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                     have q1070 := Oom.fuse_left _ _ _ _ _ _ q1069 q288 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1071 := Oom.fuse_left _ _ _ _ _ _ q1070 q363 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1072 := Oom.fuse_cancel _ _ _ _ _ _ q1071 q480 (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1073 := Oom.fuse_both _ _ _ _ _ _ q1072 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q1078 := fun (q1045 : Oom.Miss false q481 → False) (q1046 : Oom.Miss false q484 → Oom.Miss false q8 → Oom.Miss false q242 → Oom.Miss false q367 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                                       (Oom.dot (Int.negSucc 0) q480 q1047)) → Oom.Miss false q292 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q480 (Oom.dot (Int.negSucc 0) q363 q1047))) → Oom.Miss false
                                       (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q480 (Oom.dot (Int.negSucc 0) q363 (Oom.dot (Int.negSucc 0) q288 (Oom.dot (Int.ofNat 1) q178 q9))))) → False) (q1048 : Oom.Miss false q30)
                                       (q1049 : Oom.Miss false q8) (q1050 : Oom.Miss false q242) (q1051 : Oom.Miss false q367) (q1052 : Oom.Miss false q952) (q1053 : Oom.Miss false q292) (q1054 : Oom.Miss false (Oom.dot
                                       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q363 q951))) (q1055 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q363 (Oom.dot (Int.negSucc 0) q288 (Oom.dot
                                       (Int.ofNat 1) q178 (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q26 q9)))))) => have q1076 := (fun (q1057 : Oom.Holds false q481) =>
                                       have q1058 := (Oom.fuse_pos _ _ _ _ _ _ q498 rfl rfl rfl false _ q1048 q1057 :); have q1063 := (Oom.fuse_pos _ _ _ _ _ _ q1062 rfl rfl rfl false _ q1052 q1057 :);
                                       have q1067 := (Oom.fuse_pos _ _ _ _ _ _ q1066 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1054 q1057 :);
                                       have q1074 := (Oom.fuse_pos _ _ _ _ _ _ q1073 rfl rfl rfl false _ q1055 q1057 :); (q1046 q1058 q1049 q1050 q1051 q1063 q1053 q1067 q1074 :) :);
                                       (Oom.pivot _ _ (fun (q1056 : Oom.Miss false q481) => q1045 q1056) q1076 :)
                                     let q1080 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q600 (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ))
                                     have q1093 := Oom.fuse_right _ _ _ _ _ _ q567 (Oom.L n) (Int.negSucc 0) (Int.negSucc 9999) rfl
                                     have q1094 := Oom.fuse_cancel _ _ _ _ _ _ q1093 q600 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                     have q1095 := Oom.fuse_both _ _ _ _ _ _ q1094 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                     have q1097 := Oom.fuse_left _ _ _ _ _ _ q1093 q178 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1098 := Oom.fuse_left _ _ _ _ _ _ q1097 q480 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1099 := Oom.fuse_cancel _ _ _ _ _ _ q1098 q600 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                     have q1100 := Oom.fuse_both _ _ _ _ _ _ q1099 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1102 := Oom.fuse_left _ _ _ _ _ _ q1097 q363 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1103 := Oom.fuse_left _ _ _ _ _ _ q1102 q480 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1104 := Oom.fuse_cancel _ _ _ _ _ _ q1103 q600 (Int.negSucc 9999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1105 := Oom.fuse_both _ _ _ _ _ _ q1104 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1107 := Oom.fuse_both _ _ _ _ _ _ q567 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 9998) rfl
                                     have q1108 := Oom.fuse_left _ _ _ _ _ _ q1107 q178 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1109 := Oom.fuse_left _ _ _ _ _ _ q1108 q288 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1110 := Oom.fuse_left _ _ _ _ _ _ q1109 q363 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                     have q1111 := Oom.fuse_left _ _ _ _ _ _ q1110 q480 (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1112 := Oom.fuse_cancel _ _ _ _ _ _ q1111 q600 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                     have q1113 := Oom.fuse_both _ _ _ _ _ _ q1112 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q1117 := fun (q1079 : Oom.Miss false q1080 → False) (q1081 : Oom.Miss false q484 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 9999) q600 Oom.dotZ)) → Oom.Miss false q242 → Oom.Miss false q367 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 9999) q600 q552)) → Oom.Miss false q292 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 9999) q600 q554)) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                       (Int.negSucc 9999) q600 q556)) → False) (q1082 : Oom.Miss false q484) (q1083 : Oom.Miss false q8) (q1084 : Oom.Miss false q242) (q1085 : Oom.Miss false q367) (q1086 : Oom.Miss false (Oom.dot
                                       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q480 q1047))) (q1087 : Oom.Miss false q292) (q1088 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q480 (Oom.dot
                                       (Int.negSucc 0) q363 q1047)))) (q1089 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q480 (Oom.dot (Int.negSucc 0) q363 (Oom.dot (Int.negSucc 0) q288 (Oom.dot
                                       (Int.ofNat 1) q178 q9)))))) => have q1091 := (fun (q1090 : Oom.Miss false q1080) => q1079 q1090 :); have q1116 := (fun (q1092 : Oom.Holds false q1080) => have q1096 := (Oom.fuse_pos _ _ _ _ _ _ q1095
                                       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1083 q1092 :); have q1101 := (Oom.fuse_pos _ _ _ _ _ _ q1100 rfl rfl rfl false _ q1086 q1092 :);
                                       have q1106 := (Oom.fuse_pos _ _ _ _ _ _ q1105 rfl rfl rfl false _ q1088 q1092 :); have q1114 := (Oom.fuse_pos _ _ _ _ _ _ q1113 rfl rfl rfl false _ q1089 q1092 :);
                                       (q1081 q1082 q1096 q1084 q1085 q1101 q1087 q1106 q1114 :) :); (Oom.pivot _ _ q1091 q1116 :)
                                     have q1120 := fun (q1118 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q600 (Oom.dot (Int.negSucc 0) (Oom.L (n + l)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ fits
                                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q600 _ _ rfl) q1118)
                                     have q1121 := Oom.fuse_right _ _ _ _ _ _ q81 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1122 := Oom.fuse_left _ _ _ _ _ _ q1121 (Oom.L (n + l)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                     have q1123 := Oom.fuse_cancel _ _ _ _ _ _ q1122 q600 (Int.ofNat 1) (Int.ofNat 1) rfl
                                     have q1124 := Oom.fuse_both _ _ _ _ _ _ q1123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                     have q1125 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (n + l)))
                                     have q1126 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (n + l)) (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ))) q1125
                                     have q1127 := Oom.fuse_cancel _ _ _ _ _ _ q99 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                     have q1128 := Oom.fuse_cancel _ _ _ _ _ _ q1127 (Oom.L (n + l)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                     have q1129 := Oom.fuse_both _ _ _ _ _ _ q1128 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                     have q1130 := Oom.fuse_pos _ _ _ _ _ _ q1129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1126
                                     have q1131 := Oom.fuse_neg _ _ _ _ _ _ q1124 rfl rfl rfl false false q1130
                                     have q1137 := fun (q1 : Nat.le q2 n) => have q910 := (Oom.combine _ _ _ q904 q909 (Oom.Laws.L_leRow _ _ q1) :); have q911 := (Oom.combine _ _ _ q859 q864 (Oom.combine _ _ _ q885 q888 q910) :);
                                       have q912 := (Oom.combine _ _ _ q795 q800 (Oom.combine _ _ _ q831 q834 q911) :); have q913 := (Oom.combine _ _ _ q719 q722 (Oom.combine _ _ _ q755 q760 q912) :);
                                       have q914 := (Oom.combine _ _ _ q639 q642 (Oom.combine _ _ _ q684 q685 q913) :); have q915 := (Oom.combine _ _ _ q518 q546 (Oom.combine _ _ _ q593 q598 q914) :); have q916 := (Oom.combine _ _ _ q395
                                       (Oom.FM.Forward.lift1 _ _ q399 q477) q915 :); have q917 := (Oom.combine _ _ _ q314 (Oom.FM.Forward.lift3 _ _ _ _ q320 q350 q355 q361) q916 :); have q918 := (Oom.combine _ _ _ q211 q243
                                       (Oom.combine _ _ _ q262 q286 q917) :); have q919 := (Oom.combine _ _ _ q76 (Oom.FM.Forward.lift1 _ _ q80 q176) q918 :); have q1132 := (Oom.combine _ _ _ q1117 (Oom.FM.Forward.lift1 _ _ q1120 q1131)
                                       (Oom.combine _ _ _ q684 q685 q913) :); have q1133 := (Oom.combine _ _ _ q1044 (Oom.FM.Forward.lift1 _ _ q399 q477) (Oom.combine _ _ _ q1078 q546 q1132) :); have q1134 := (Oom.combine _ _ _ q1016
                                       (Oom.FM.Forward.lift3 _ _ _ _ q320 q350 q355 q361) q1133 :); have q1135 := (Oom.combine _ _ _ q981 q243 (Oom.combine _ _ _ q996 q286 q1134) :); have q1136 := (Oom.combine _ _ _ q948
                                       (Oom.FM.Forward.lift1 _ _ q80 q176) q1135 :); (Oom.combine _ _ _ q24 q919 q1136 :)
                                     exact Nat.lt_of_not_ge q1137)
    unfold quality; omega

set_option maxHeartbeats 4000000 in
lemma append_sound : (append hv hw).Sound 0 (n + l) (quality c (n + l)) where
  width_le := by
    change width (v.Seed × w.Seed) ≤ _
    rw [width_prod, add_mul]
    exact Nat.add_le_add hv.width_le hw.width_le
  count := by
    change Nat.card (v.Index ⊕ w.Index) ≤ _
    rw [Nat.card_sum, add_mul]
    exact Nat.add_le_add hv.count hw.count
  before := by
    rw [zero_add]
    exact v.tape.before_join w.tape (by simpa using hv.before) hw.after
      (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) hw.before
  after _ := by unfold floorAt; simp
  dict := by
    have d : Reserved 0 n v.need := by simpa using hv.dict
    rw [zero_add]; exact d.and hw.dict
  gates := by
    change Gates (fun p : s.Public × v.Seed × w.Seed =>
      let a := v.plan (p.1, p.2.1)
      let b := w.plan (a.1, p.2.2)
      (b.1, serialTest a.2 b.2)) _
    (suffices q0 : 0 + 0 + (n * charge c - 1) + (0 + 0 + (l * charge c - 1) + (0 + (0 + 0 + 1 + (0 + 0 + 0)))) ≤ (n + l) * charge c - 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @Cost.own (s.Public × v.Seed × w.Seed) instBusProd
        have q2 := Cost.fst (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q1)
        have q3 := Cost.pair (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q1) q2
        have q4 := @Cost.last (s.Public × v.Seed × w.Seed) (t.Public × Prop × (v.Index → Scale.Job c)) instBusProd (Deck.own (s.Public × v.Seed × w.Seed)) (fun s_1 => plan v (s_1.1, s_1.2.1))
        have q5 := @Cost.weaken _ _ _ (t.Public × Prop × (v.Index → Scale.Job c)) _ instBusProd _ (fun s => s) q1 (fun s_1 => plan v (s_1.1, s_1.2.1))
        have q6 := Cost.map (Cost.pair (Cost.fst q4) (Cost.snd (Cost.snd q5))) (Sound.gates hw)
        have q7 := @Cost.weaken _ _ _ (u.Public × Prop × (w.Index → Scale.Job c)) _ instBusProd _ _ q4 (fun s_1 => plan w (((fun s_2 => plan v (s_2.1, s_2.2.1)) s_1).1, s_1.2.2))
        have q8 := @Cost.last (s.Public × v.Seed × w.Seed) (u.Public × Prop × (w.Index → Scale.Job c)) instBusProd (Deck.add (Deck.own (s.Public × v.Seed × w.Seed)) fun s_1 => plan v (s_1.1, s_1.2.1)) (fun s_1 => plan w (((fun s_2 => plan v
          (s_2.1, s_2.2.1)) s_1).1, s_1.2.2))
        have q9 := Cost.pair (Cost.fst (Cost.snd q7)) (Cost.fst (Cost.snd q8))
        have q10 := Cost.pair (Cost.map q9 Gates.andProp) (@Cost.map _ _ _ _ _ _ _ _ _ _ (@Cost.pair _ _ _ _ _ _ _ _ _ _ (@Cost.snd _ _ Prop _ _ _ _ _ (Cost.snd q7)) (@Cost.snd _ _ Prop _ _ _ _ _ (Cost.snd q8))) (@concat_gates _ _ _ _))
        have q11 := Cost.fst q8
        have q12 := @Cost.pair (s.Public × v.Seed × w.Seed) ((0 : ℕ) :) (((0 + 0 + 1 + (0 + 0 + 0)) : ℕ) :) u.Public (Prop × (v.Index ⊕ w.Index → Scale.Job c)) _ _ (((Deck.add (Deck.add (Deck.own (s.Public × v.Seed × w.Seed)) fun s_1 =>
          plan v (s_1.1, s_1.2.1)) fun s_1 => plan w (((fun s_2 => plan v (s_2.1, s_2.2.1)) s_1).1, s_1.2.2)) : (Deck (s.Public × v.Seed × w.Seed))) :) (((fun s_1 => ((fun s_2 => plan w (((fun s_3 => plan v
          (s_3.1, s_3.2.1)) s_2).1, s_2.2.2)) s_1).1) : (s.Public × v.Seed × w.Seed → u.Public)) :) (((fun s_1 => serialTest ((fun s_2 => plan v (s_2.1, s_2.2.1)) s_1).2 ((fun s_2 => plan w (((fun s_3 => plan v
          (s_3.1, s_3.2.1)) s_2).1, s_2.2.2)) s_1).2) : (s.Public × v.Seed × w.Seed → Prop × (v.Index ⊕ w.Index → Scale.Job c))) :) q11 q10
        have q13 := Cost.bind (Cost.map q3 (Sound.gates hv)) (Cost.bind q6 q12)
        exact Cost.le q13 q0))
    have : 0 < charge c := by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                               have q3 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                               let q4 := Oom.L (charge c)
                               have q5 := Oom.fuse_cancel _ _ _ _ _ _ q3 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q7 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                               have q8 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q9 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                               have q10 := Oom.fuse_pos _ _ _ _ _ _ q9 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                               have q11 := Oom.fuse_neg _ _ _ _ _ _ q6 rfl rfl rfl false false q10
                               let q12 := Oom.V c.S
                               have q13 := Oom.fuse_right _ _ _ _ _ _ q7 q12 (Int.negSucc 1000009999999999999999999995) (Int.negSucc 1000009999999999999999999995) rfl
                               let q14 := Oom.V c.dJ
                               have q15 := Oom.fuse_right _ _ _ _ _ _ q13 q14 (Int.negSucc 1000000000000000000999999999999999989) (Int.negSucc 1000000000000000000999999999999999989) rfl
                               have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 q4 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q18 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990) (Int.ofNat 1)
                               have q19 := Oom.fuse_both _ _ _ _ _ _ q18 q12 (Int.negSucc 1000009999999999999999999995) (Int.negSucc 999999999999999999999999999999999999)
                                 (Int.negSucc 1000000000000000000999999999999999990000000001000009999999999999999999995) rfl
                               have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q14 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               let q23 := Oom.V (shield 1000000000000000000 * c.dS)
                               have q25 := fun (q22 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.negSucc 0) q23 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
                                 (@Oom.Order.step _ _ q23 q12 _ _ rfl) q22)
                               have q26 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                               have q27 := Oom.fuse_left _ _ _ _ _ _ q26 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                               have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q23 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q29 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q30 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q29
                               let q32 := Oom.V (shield 1000000000000000000 * c.R)
                               have q34 := fun (q31 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q32 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q32 _ _ _ rfl) q31)
                               let q36 := Oom.V (shield 1000000000000000000 * c.R0)
                               have q38 := fun (q35 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q36 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q36 _ _ _ rfl) q35)
                               have q39 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                               let q42 := Oom.V (shield 1000000000000000000 * c.M)
                               have q44 := fun (q41 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q42 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q42 _ _ _ rfl) q41)
                               have q45 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                               have q49 := fun (q47 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                 (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q47)
                               have q50 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                               have q51 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q50)
                               have q52 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                               have q54 := Oom.fuse_pos _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q51
                               have q55 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                               have q58 := Oom.fuse_neg _ _ _ _ _ _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q54
                               have q59 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q49 q58)
                               have q60 := Oom.fuse_pos _ _ _ _ _ _ q46 rfl rfl rfl true _ Oom.miss_zero q59
                               have q61 := Oom.fuse_left _ _ _ _ _ _ q26 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                               have q62 := Oom.fuse_cancel _ _ _ _ _ _ q61 q42 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q63 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                               have q64 := Oom.fuse_both _ _ _ _ _ _ q62 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q63
                               have q65 := Oom.fuse_neg _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q60
                               have q66 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q42 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q65
                               have q67 := Oom.fuse_cancel _ _ _ _ _ _ q7 q42 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                               have q69 := Oom.fuse_pos _ _ _ _ _ _ q68 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q66)
                               have q70 := Oom.fuse_left _ _ _ _ _ _ q2 q42 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q71 := Oom.fuse_cancel _ _ _ _ _ _ q70 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q63
                               have q73 := Oom.fuse_neg _ _ _ _ _ _ q72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q69
                               have q74 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q44 q73)
                               have q75 := Oom.fuse_pos _ _ _ _ _ _ q40 rfl rfl rfl true _ Oom.miss_zero q74
                               have q76 := Oom.fuse_left _ _ _ _ _ _ q26 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                               have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q36 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q78 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                               have q79 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q78
                               have q80 := Oom.fuse_neg _ _ _ _ _ _ q79 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q75
                               have q81 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q36 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q80
                               have q82 := Oom.fuse_cancel _ _ _ _ _ _ q7 q36 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                               have q84 := Oom.fuse_pos _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q81)
                               have q85 := Oom.fuse_left _ _ _ _ _ _ q2 q36 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q78
                               have q88 := Oom.fuse_neg _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q84
                               have q89 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q38 q88)
                               have q90 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                               have q92 := Oom.fuse_pos _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q89
                               have q93 := Oom.fuse_left _ _ _ _ _ _ q26 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                               have q94 := Oom.fuse_cancel _ _ _ _ _ _ q93 q32 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q95 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q96 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q95
                               have q97 := Oom.fuse_neg _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q92
                               have q98 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q32 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q97
                               have q99 := Oom.fuse_cancel _ _ _ _ _ _ q7 q32 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                               have q101 := Oom.fuse_pos _ _ _ _ _ _ q100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q98)
                               have q102 := Oom.fuse_left _ _ _ _ _ _ q2 q32 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q95
                               have q105 := Oom.fuse_neg _ _ _ _ _ _ q104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q101
                               have q106 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q34 q105)
                               have q107 := Oom.fuse_cancel _ _ _ _ _ _ q7 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                               have q109 := Oom.fuse_pos _ _ _ _ _ _ q108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q106
                               have q110 := Oom.fuse_neg _ _ _ _ _ _ q30 rfl rfl rfl false false q109
                               have q111 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q23 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q110
                               have q112 := Oom.fuse_cancel _ _ _ _ _ _ q7 q23 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q113 := Oom.fuse_both _ _ _ _ _ _ q112 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                               have q114 := Oom.fuse_pos _ _ _ _ _ _ q113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q111)
                               have q115 := Oom.fuse_left _ _ _ _ _ _ q2 q23 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q29
                               have q118 := Oom.fuse_neg _ _ _ _ _ _ q117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q114
                               have q119 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q25 q118)
                               have q120 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000001000009999999999999999999996)
                                 (Int.ofNat 1000000000000000000999999999999999990000000001000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 q12 (Int.negSucc 1000000000000000000999999999999999990000000001000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q122 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000001000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q123 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q122
                               have q124 := Oom.fuse_pos _ _ _ _ _ _ q123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q119
                               let q126 := Oom.V (shield 1000000000000000000 * c.dp)
                               have q128 := fun (q125 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q14 (Oom.dot (Int.negSucc 0) q126 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _
                                 (@Oom.Order.step _ _ q126 q14 _ _ rfl) q125)
                               have q129 := Oom.fuse_right _ _ _ _ _ _ q2 q12 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                               have q130 := Oom.fuse_left _ _ _ _ _ _ q129 q126 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 q14 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q133 := Oom.fuse_right _ _ _ _ _ _ q26 q12 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                               let q134 := Oom.V c.dp
                               have q135 := Oom.fuse_left _ _ _ _ _ _ q133 q134 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                               have q136 := Oom.fuse_cancel _ _ _ _ _ _ q135 q126 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               let q139 := Oom.V (shield 1000000000000000000 * c.S)
                               have q141 := fun (q138 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q134 (Oom.dot (Int.negSucc 0) q139 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q139 q134 _ _ rfl) q138)
                               have q142 := Oom.fuse_right _ _ _ _ _ _ q2 q12 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                               have q143 := Oom.fuse_left _ _ _ _ _ _ q142 q139 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 q134 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q146 := Oom.fuse_cancel _ _ _ _ _ _ q7 q12 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                               have q147 := Oom.fuse_cancel _ _ _ _ _ _ q146 q139 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q149 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q139 (Oom.dot (Int.negSucc 999999999999999999) q12 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                                 (shield_eq 1000000000000000000))
                               have q150 := Oom.fuse_pos _ _ _ _ _ _ q148 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q149
                               have q151 := Oom.fuse_neg _ _ _ _ _ _ q145 rfl rfl rfl false false q150
                               have q152 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q141 q151)
                               have q153 := Oom.fuse_cancel _ _ _ _ _ _ q146 q134 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q154 := Oom.fuse_both _ _ _ _ _ _ q153 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q155 := Oom.fuse_pos _ _ _ _ _ _ q154 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q152
                               have q156 := Oom.fuse_neg _ _ _ _ _ _ q137 rfl rfl rfl false false q155
                               have q157 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q126 (Oom.dot (Int.negSucc 999999999999999999) q134 Oom.dotZ)))) _
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q156
                               have q158 := Oom.fuse_cancel _ _ _ _ _ _ q7 q12 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                               have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 q126 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q161 := Oom.fuse_pos _ _ _ _ _ _ q160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q157)
                               have q162 := Oom.fuse_neg _ _ _ _ _ _ q132 rfl rfl rfl false false q161
                               have q163 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q128 q162)
                               have q164 := Oom.fuse_pos _ _ _ _ _ _ q21 rfl rfl rfl false _ q124 q163
                               let q166 := Oom.L (toll c (shield 1000000000))
                               have q167 := Oom.eq_le _ (charge c) (@Eq.refl ℕ (toll c (shield 1000000000)))
                               have q169 := fun (q165 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4 (Oom.dot (Int.negSucc 0) q166 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q167 (@Oom.Order.restore _ _ _ _
                                 (@Oom.Order.step _ _ q166 q4 _ _ rfl) q165)
                               have q170 := Oom.fuse_right _ _ _ _ _ _ q2 q12 (Int.negSucc 1000009999999999999999999995) (Int.ofNat 1000009999999999999999999996) rfl
                               have q171 := Oom.fuse_right _ _ _ _ _ _ q170 q14 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1000000000000000000999999999999999990) rfl
                               have q172 := Oom.fuse_left _ _ _ _ _ _ q171 q166 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q173 := Oom.fuse_cancel _ _ _ _ _ _ q172 q4 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q174 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q175 := Oom.fuse_cancel _ _ _ _ _ _ q7 q12 (Int.ofNat 1000009999999999999999999996) (Int.negSucc 1000009999999999999999999995) rfl
                               have q176 := Oom.fuse_cancel _ _ _ _ _ _ q175 q14 (Int.ofNat 1000000000000000000999999999999999990) (Int.negSucc 1000000000000000000999999999999999989) rfl
                               have q177 := Oom.fuse_cancel _ _ _ _ _ _ q176 q166 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               let q180 := shield 1000000000 * c.dp
                               let q181 := 2 ^ q180
                               let q182 := Oom.L (c.E / c.H * q181)
                               have q184 := fun (q179 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q166 (Oom.dot (Int.negSucc 0) q182 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q182 q166 _ _ rfl) q179)
                               let q186 := Oom.L q181
                               let q187 := Oom.L (c.E / c.H)
                               let q188 := Oom.dot (Int.negSucc 0) q187 Oom.dotZ
                               have q192 := fun (q185 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q182 (Oom.dot (Int.negSucc 0) q186 q188)))) (q189 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q188))
                                 (q190 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q186 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q182 _ _ _
                                 (@Oom.Order.step _ _ q187 q186 _ q188 rfl) rfl) q185) q189 q190
                               have q193 := Oom.fuse_left _ _ _ _ _ _ q171 q187 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q194 := Oom.fuse_left _ _ _ _ _ _ q193 q186 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q195 := Oom.fuse_cancel _ _ _ _ _ _ q194 q182 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q197 := Oom.fuse_both _ _ _ _ _ _ q7 q12 (Int.ofNat 1000009999999999999999999996) (Int.negSucc 999999999999999999999999999) (Int.ofNat 9999999999999999999996) rfl
                               have q198 := Oom.fuse_left _ _ _ _ _ _ q197 q14 (Int.ofNat 1000000000000000000999999999999999990) (Int.ofNat 1000000000000000000999999999999999990) rfl
                               have q199 := Oom.fuse_left _ _ _ _ _ _ q198 q187 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q200 := Oom.fuse_cancel _ _ _ _ _ _ q199 q186 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q201 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q202 := Oom.fuse_cancel _ _ _ _ _ _ q7 q12 (Int.ofNat 9999999999999999999996) (Int.negSucc 9999999999999999999995) rfl
                               have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 q14 (Int.ofNat 1000000000000000000999999999999999990) (Int.negSucc 1000000000000000000999999999999999989) rfl
                               have q204 := Oom.fuse_cancel _ _ _ _ _ _ q203 q187 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q206 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                               have q207 := Oom.binary_eq _ _ (Scale.T_eq c) (Binary.pow c.dT q206)
                               have q208 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q206)
                               have q209 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q208)
                               have q210 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q206)
                               have q211 := Binary.div (Binary.mul (Binary.pow c.h q206) q209) (Binary.pow 4 q210)
                               have q212 := Binary.mul q207 (Oom.binary_eq _ _ (Scale.P_eq c) q211)
                               have q213 := Oom.binary_eq _ _ (Scale.H_eq c) (Binary.pow c.dH q206)
                               have q214 := Oom.Laws.L_div_exact _ _ _ rfl (Oom.binary_eq _ _ (Scale.E_eq c) q212) q213
                               have q215 := Oom.fuse_right _ _ _ _ _ _ q2 q12 (Int.negSucc 9999999999999999999995) (Int.ofNat 9999999999999999999996) rfl
                               have q216 := Oom.fuse_right _ _ _ _ _ _ q215 q14 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1000000000000000000999999999999999990) rfl
                               let q217 := Oom.L c.H
                               have q218 := Oom.fuse_left _ _ _ _ _ _ q216 q217 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q219 := Oom.fuse_left _ _ _ _ _ _ q218 (Oom.L c.E) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q220 := Oom.fuse_cancel _ _ _ _ _ _ q219 q187 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q222 := Oom.fuse_both _ _ _ _ _ _ q202 q14 (Int.ofNat 1000000000000000000999999999999999990) (Int.negSucc 1000000000000000000999999999999999999) (Int.negSucc 9) rfl
                               have q223 := Oom.fuse_left _ _ _ _ _ _ q222 q217 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q224 := Oom.fuse_cancel _ _ _ _ _ _ q223 (Oom.L c.E) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q226 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.H_eq c))
                               have q227 := Oom.fuse_right _ _ _ _ _ _ q2 q14 (Int.ofNat 10) (Int.negSucc 9) rfl
                               let q228 := Oom.L (2 ^ c.dH)
                               have q229 := Oom.fuse_left _ _ _ _ _ _ q227 q228 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 q217 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q232 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
                               have q233 := Oom.fuse_cancel _ _ _ _ _ _ q7 q14 (Int.negSucc 9) (Int.ofNat 10) rfl
                               let q234 := Oom.V (10 * c.dJ)
                               have q235 := Oom.fuse_cancel _ _ _ _ _ _ q233 q234 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q236 := Oom.fuse_both _ _ _ _ _ _ q235 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q237 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                               have q238 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q234 (Oom.dot (Int.ofNat 10) q14 Oom.dotZ))) q237
                               have q239 := Oom.fuse_pos _ _ _ _ _ _ q236 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q238
                               have q240 := Oom.fuse_left _ _ _ _ _ _ q227 q234 (Int.ofNat 1) (Int.ofNat 1) rfl
                               let q241 := Oom.V c.dH
                               have q242 := Oom.fuse_cancel _ _ _ _ _ _ q240 q241 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q243 := Oom.fuse_both _ _ _ _ _ _ q242 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q244 := Oom.fuse_neg _ _ _ _ _ _ q243 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q239
                               have q245 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q241 (Oom.dot (Int.ofNat 1) q234 Oom.dotZ)))) _ q232 q244
                               have q246 := Oom.fuse_cancel _ _ _ _ _ _ q233 q241 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q247 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q248 := Oom.fuse_pos _ _ _ _ _ _ q247 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q245)
                               have q249 := Oom.fuse_left _ _ _ _ _ _ q227 q241 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q250 := Oom.fuse_cancel _ _ _ _ _ _ q249 q228 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q251 := Oom.fuse_both _ _ _ _ _ _ q250 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q252 := Oom.fuse_neg _ _ _ _ _ _ q251 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q248
                               have q253 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q228 (Oom.dot (Int.ofNat 1) q241 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                 (2 ^ c.dH))) q252
                               have q254 := Oom.fuse_cancel _ _ _ _ _ _ q233 q228 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q255 := Oom.fuse_both _ _ _ _ _ _ q254 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q256 := Oom.fuse_pos _ _ _ _ _ _ q255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q253)
                               have q257 := Oom.fuse_neg _ _ _ _ _ _ q231 rfl rfl rfl false false q256
                               have q258 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q217 (Oom.dot (Int.ofNat 1) q228 Oom.dotZ)))) _ q226 q257
                               have q259 := Oom.fuse_cancel _ _ _ _ _ _ q233 q217 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q261 := Oom.fuse_pos _ _ _ _ _ _ q260 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q258)
                               let q263 := Oom.L (c.T * c.P)
                               have q265 := fun (q262 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.E) (Oom.dot (Int.negSucc 0) q263 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                 (Scale.E_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q263 _ _ _ rfl) q262)
                               have q266 := Oom.fuse_right _ _ _ _ _ _ q215 q14 (Int.negSucc 1000000000000000000999999999999999999) (Int.ofNat 1000000000000000001000000000000000000) rfl
                               have q267 := Oom.fuse_left _ _ _ _ _ _ q266 q263 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q268 := Oom.fuse_cancel _ _ _ _ _ _ q267 (Oom.L c.E) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q269 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               let q271 := Oom.L c.P
                               let q272 := Oom.L c.T
                               have q276 := fun (q270 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q263 (Oom.dot (Int.negSucc 0) q271 (Oom.dot (Int.negSucc 0) q272 Oom.dotZ))))) (q273 : Oom.Miss false (Oom.dot
                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q272 Oom.dotZ))) (q274 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q271 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q263 _ _ _ (@Oom.Order.step _ _ q272 q271 _ _ rfl) rfl) q270) q273 q274
                               have q277 := Oom.fuse_left _ _ _ _ _ _ q266 q272 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q278 := Oom.fuse_left _ _ _ _ _ _ q277 q271 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q279 := Oom.fuse_cancel _ _ _ _ _ _ q278 q263 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q280 := Oom.fuse_both _ _ _ _ _ _ q279 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q281 := Oom.fuse_both _ _ _ _ _ _ q202 q14 (Int.ofNat 1000000000000000001000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                               have q282 := Oom.fuse_left _ _ _ _ _ _ q281 q272 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q283 := Oom.fuse_cancel _ _ _ _ _ _ q282 q271 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               let q286 := Oom.L (2 ^ c.dT)
                               have q288 := fun (q285 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q272 (Oom.dot (Int.negSucc 0) q286 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                 (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q286 q272 _ _ rfl) q285)
                               have q289 := Oom.fuse_right _ _ _ _ _ _ q2 q14 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                               have q290 := Oom.fuse_left _ _ _ _ _ _ q289 q286 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q291 := Oom.fuse_cancel _ _ _ _ _ _ q290 q272 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               let q294 := Oom.V c.dT
                               let q295 := Oom.V (shield 1000000000000000000 * c.dJ)
                               have q297 := fun (q293 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q294 (Oom.dot (Int.negSucc 0) q295 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c)
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q295 q294 _ _ rfl) q293)
                               have q298 := Oom.fuse_cancel _ _ _ _ _ _ q7 q14 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                               have q299 := Oom.fuse_cancel _ _ _ _ _ _ q298 q295 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q301 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q295 (Oom.dot (Int.negSucc 999999999999999999) q14 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                                 (shield_eq 1000000000000000000))
                               have q302 := Oom.fuse_pos _ _ _ _ _ _ q300 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q301
                               have q303 := Oom.fuse_left _ _ _ _ _ _ q289 q295 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q304 := Oom.fuse_cancel _ _ _ _ _ _ q303 q294 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q306 := Oom.fuse_neg _ _ _ _ _ _ q305 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q302
                               have q307 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q297 q306)
                               have q308 := Oom.fuse_cancel _ _ _ _ _ _ q298 q294 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q309 := Oom.fuse_both _ _ _ _ _ _ q308 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q310 := Oom.fuse_pos _ _ _ _ _ _ q309 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q307
                               have q311 := Oom.fuse_left _ _ _ _ _ _ q289 q294 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q312 := Oom.fuse_cancel _ _ _ _ _ _ q311 q286 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q314 := Oom.fuse_neg _ _ _ _ _ _ q313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q310
                               have q315 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q286 (Oom.dot (Int.negSucc 0) q294 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                 (2 ^ c.dT))) q314
                               have q316 := Oom.fuse_cancel _ _ _ _ _ _ q298 q286 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q317 := Oom.fuse_both _ _ _ _ _ _ q316 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q318 := Oom.fuse_pos _ _ _ _ _ _ q317 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q315)
                               have q319 := Oom.fuse_neg _ _ _ _ _ _ q292 rfl rfl rfl false false q318
                               have q320 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q288 q319)
                               have q321 := Oom.fuse_cancel _ _ _ _ _ _ q298 q272 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q322 := Oom.fuse_both _ _ _ _ _ _ q321 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q323 := Oom.fuse_pos _ _ _ _ _ _ q322 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q320
                               let q325 := 2 ^ c.h
                               let q326 := Oom.L (q325 * c.h / c.s ^ 4)
                               have q328 := fun (q324 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q271 (Oom.dot (Int.negSucc 0) q326 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _
                                 (Scale.P_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q326 q271 _ _ rfl) q324)
                               have q329 := Oom.fuse_right _ _ _ _ _ _ q215 q14 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                               have q330 := Oom.fuse_left _ _ _ _ _ _ q329 q326 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q331 := Oom.fuse_cancel _ _ _ _ _ _ q330 q271 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               let q333 := Oom.L (c.s ^ 4)
                               have q334 := Oom.fuse_left _ _ _ _ _ _ q329 q333 (Int.ofNat 1) (Int.ofNat 1) rfl
                               let q335 := Oom.L (q325 * c.h)
                               have q336 := Oom.fuse_left _ _ _ _ _ _ q334 q335 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q337 := Oom.fuse_cancel _ _ _ _ _ _ q336 q326 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q339 := Oom.fuse_both _ _ _ _ _ _ q7 q12 (Int.ofNat 9999999999999999999996) (Int.negSucc 9999999999999999999999) (Int.negSucc 3) rfl
                               have q340 := Oom.fuse_cancel _ _ _ _ _ _ q339 q14 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                               have q341 := Oom.fuse_left _ _ _ _ _ _ q340 q333 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q342 := Oom.fuse_cancel _ _ _ _ _ _ q341 q335 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q343 := Oom.fuse_both _ _ _ _ _ _ q342 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q344 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                               have q345 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                               have q346 := Oom.fuse_right _ _ _ _ _ _ q345 q12 (Int.ofNat 4) (Int.negSucc 0) rfl
                               let q347 := Oom.L c.s
                               have q348 := Oom.fuse_left _ _ _ _ _ _ q346 q347 (Int.ofNat 4) (Int.ofNat 1) rfl
                               have q349 := Oom.fuse_cancel _ _ _ _ _ _ q348 q333 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q350 := Oom.fuse_both _ _ _ _ _ _ q349 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q351 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                               have q352 := Oom.fuse_right _ _ _ _ _ _ q2 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                               let q353 := Oom.L (2 ^ c.S)
                               have q354 := Oom.fuse_left _ _ _ _ _ _ q352 q353 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q355 := Oom.fuse_cancel _ _ _ _ _ _ q354 q347 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q356 := Oom.fuse_both _ _ _ _ _ _ q355 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q357 := Oom.fuse_cancel _ _ _ _ _ _ q7 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q358 := Oom.fuse_cancel _ _ _ _ _ _ q357 q353 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q359 := Oom.fuse_both _ _ _ _ _ _ q358 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q360 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q353 (Oom.dot (Int.ofNat 1) q12 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S)))
                               have q361 := Oom.fuse_pos _ _ _ _ _ _ q359 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q360
                               have q362 := Oom.fuse_neg _ _ _ _ _ _ q356 rfl rfl rfl false false q361
                               have q363 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q347 (Oom.dot (Int.ofNat 1) q353 Oom.dotZ)))) _ q351 q362
                               have q364 := Oom.fuse_cancel _ _ _ _ _ _ q357 q347 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q365 := Oom.fuse_both _ _ _ _ _ _ q364 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q366 := Oom.fuse_pos _ _ _ _ _ _ q365 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q363)
                               have q367 := Oom.fuse_neg _ _ _ _ _ _ q350 rfl rfl rfl false false q366
                               have q368 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q369 := Oom.fuse_cancel _ _ _ _ _ _ q368 q12 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q370 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q371 := Oom.fuse_both _ _ _ _ _ _ q369 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q370
                               have q372 := Oom.fuse_pos _ _ _ _ _ _ q371 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q119
                               have q373 := Oom.fuse_right _ _ _ _ _ _ q2 q12 (Int.ofNat 4) (Int.negSucc 3) rfl
                               have q374 := Oom.fuse_cancel _ _ _ _ _ _ q373 q333 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q375 := Oom.fuse_both _ _ _ _ _ _ q374 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q376 := Oom.fuse_neg _ _ _ _ _ _ q375 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q372
                               let q377 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q333 Oom.dotZ)
                               have q378 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q333 (Oom.dot (Int.ofNat 4) q347 Oom.dotZ)))) (Oom.Miss false q377) _ q344 q367 q376
                               have q379 := Oom.fuse_cancel _ _ _ _ _ _ q7 q12 (Int.negSucc 3) (Int.ofNat 4) rfl
                               have q380 := Oom.fuse_cancel _ _ _ _ _ _ q379 q333 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q382 := Oom.fuse_pos _ _ _ _ _ _ q381 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q378)
                               let q384 := Oom.L c.h
                               let q385 := Oom.L q325
                               let q386 := Oom.dot (Int.negSucc 0) q385 Oom.dotZ
                               have q390 := fun (q383 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q335 (Oom.dot (Int.negSucc 0) q384 q386)))) (q387 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q386))
                                 (q388 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q384 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q335 _ _ _
                                 (@Oom.Order.step _ _ q385 q384 _ q386 rfl) rfl) q383) q387 q388
                               have q391 := Oom.fuse_right _ _ _ _ _ _ q2 q12 (Int.negSucc 9999999999999999999999) (Int.ofNat 10000000000000000000000) rfl
                               have q392 := Oom.fuse_right _ _ _ _ _ _ q391 q14 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                               have q393 := Oom.fuse_left _ _ _ _ _ _ q392 q385 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q394 := Oom.fuse_left _ _ _ _ _ _ q393 q384 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q395 := Oom.fuse_cancel _ _ _ _ _ _ q394 q335 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q396 := Oom.fuse_both _ _ _ _ _ _ q395 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q397 := Oom.fuse_cancel _ _ _ _ _ _ q7 q12 (Int.ofNat 10000000000000000000000) (Int.negSucc 9999999999999999999999) rfl
                               have q398 := Oom.fuse_left _ _ _ _ _ _ q397 q14 (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1000000000000000000000000000000000000) rfl
                               have q399 := Oom.fuse_left _ _ _ _ _ _ q398 q385 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q400 := Oom.fuse_cancel _ _ _ _ _ _ q399 q384 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q401 := Oom.fuse_both _ _ _ _ _ _ q400 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q402 := Oom.fuse_right _ _ _ _ _ _ q2 q14 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                               have q403 := Oom.fuse_left _ _ _ _ _ _ q402 (Oom.V c.h) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q404 := Oom.fuse_cancel _ _ _ _ _ _ q403 q385 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q405 := Oom.fuse_both _ _ _ _ _ _ q404 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               let q407 := Oom.V (shield 1000000000000000000 * c.dT)
                               have q409 := fun (q406 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.h) (Oom.dot (Int.negSucc 0) q407 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.h_lower c)
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q407 _ _ _ rfl) q406)
                               have q410 := Oom.fuse_right _ _ _ _ _ _ q26 q14 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                               have q411 := Oom.fuse_left _ _ _ _ _ _ q410 q294 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                               have q412 := Oom.fuse_cancel _ _ _ _ _ _ q411 q407 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q413 := Oom.fuse_both _ _ _ _ _ _ q412 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q414 := Oom.fuse_neg _ _ _ _ _ _ q413 rfl rfl rfl false false q310
                               have q415 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q407 (Oom.dot (Int.negSucc 999999999999999999) q294 Oom.dotZ)))) _
                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q414
                               have q416 := Oom.fuse_cancel _ _ _ _ _ _ q7 q14 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                               have q417 := Oom.fuse_cancel _ _ _ _ _ _ q416 q407 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q419 := Oom.fuse_pos _ _ _ _ _ _ q418 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q415)
                               have q420 := Oom.fuse_left _ _ _ _ _ _ q402 q407 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q421 := Oom.fuse_cancel _ _ _ _ _ _ q420 (Oom.V c.h) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q422 := Oom.fuse_both _ _ _ _ _ _ q421 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q423 := Oom.fuse_neg _ _ _ _ _ _ q422 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q419
                               have q424 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q409 q423)
                               have q425 := Oom.fuse_cancel _ _ _ _ _ _ q416 (Oom.V c.h) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q426 := Oom.fuse_both _ _ _ _ _ _ q425 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q427 := Oom.fuse_pos _ _ _ _ _ _ q426 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q424
                               have q428 := Oom.fuse_neg _ _ _ _ _ _ q405 rfl rfl rfl false false q427
                               have q429 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q385 (Oom.dot (Int.negSucc 0) (Oom.V c.h) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _
                                 (@Eq.refl ℕ q325)) q428
                               have q430 := Oom.fuse_cancel _ _ _ _ _ _ q416 q385 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q431 := Oom.fuse_both _ _ _ _ _ _ q430 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q432 := Oom.fuse_pos _ _ _ _ _ _ q431 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q429)
                               let q434 := Oom.L (c.p ^ shield 10000)
                               have q436 := fun (q433 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q384 (Oom.dot (Int.negSucc 0) q434 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                 (Scale.h_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q434 q384 _ _ rfl) q433)
                               have q437 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000)) _ (shield_eq 10000) (@Eq.refl Bool true)
                               have q438 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                               have q439 := Oom.fuse_right _ _ _ _ _ _ q438 q12 (Int.negSucc 9999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                               have q440 := Oom.fuse_left _ _ _ _ _ _ q439 (Oom.L c.p) (Int.negSucc 9999) (Int.negSucc 0) rfl
                               have q441 := Oom.fuse_cancel _ _ _ _ _ _ q440 q434 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q442 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               let q444 := Oom.L (2 ^ c.dp)
                               have q446 := fun (q443 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) q444 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                 (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q444 _ _ _ rfl) q443)
                               have q447 := Oom.fuse_left _ _ _ _ _ _ q142 q134 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q448 := Oom.fuse_cancel _ _ _ _ _ _ q447 q444 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q449 := Oom.fuse_both _ _ _ _ _ _ q448 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q450 := Oom.fuse_neg _ _ _ _ _ _ q449 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q155
                               have q451 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q444 (Oom.dot (Int.negSucc 0) q134 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                 (2 ^ c.dp))) q450
                               have q452 := Oom.fuse_cancel _ _ _ _ _ _ q146 q444 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q454 := Oom.fuse_pos _ _ _ _ _ _ q453 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q451)
                               have q455 := Oom.fuse_left _ _ _ _ _ _ q142 q444 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q456 := Oom.fuse_cancel _ _ _ _ _ _ q455 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q457 := Oom.fuse_both _ _ _ _ _ _ q456 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q458 := Oom.fuse_neg _ _ _ _ _ _ q457 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q454
                               have q459 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q446 q458)
                               have q460 := Oom.fuse_cancel _ _ _ _ _ _ q146 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q462 := Oom.fuse_pos _ _ _ _ _ _ q461 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q459
                               have q463 := Oom.fuse_neg _ _ _ _ _ _ q442 rfl rfl rfl false false q462
                               have q464 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q434 (Oom.dot (Int.negSucc 9999) (Oom.L c.p) Oom.dotZ)))) _ q437 q463
                               have q465 := Oom.fuse_cancel _ _ _ _ _ _ q397 q434 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q467 := Oom.fuse_pos _ _ _ _ _ _ q466 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q464)
                               have q468 := Oom.fuse_left _ _ _ _ _ _ q391 q434 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q469 := Oom.fuse_cancel _ _ _ _ _ _ q468 q384 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q470 := Oom.fuse_both _ _ _ _ _ _ q469 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q471 := Oom.fuse_neg _ _ _ _ _ _ q470 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q467
                               have q472 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q436 q471)
                               have q473 := Oom.fuse_pos _ _ _ _ _ _ q401 rfl rfl rfl true _ q432 q472
                               have q474 := Oom.fuse_neg _ _ _ _ _ _ q396 rfl rfl rfl false false q473
                               have q475 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                               have q476 := Oom.fuse_right _ _ _ _ _ _ q475 q12 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                               have q477 := Oom.fuse_cancel _ _ _ _ _ _ q476 q14 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q478 := Oom.fuse_both _ _ _ _ _ _ q477 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q479 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q480 := Oom.fuse_cancel _ _ _ _ _ _ q479 q12 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q481 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q482 := Oom.fuse_both _ _ _ _ _ _ q480 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q481
                               have q483 := Oom.fuse_pos _ _ _ _ _ _ q482 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q119
                               have q484 := Oom.fuse_pos _ _ _ _ _ _ q478 rfl rfl rfl false _ q483 q163
                               have q485 := Oom.fuse_right _ _ _ _ _ _ q7 q14 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                               have q486 := Oom.fuse_cancel _ _ _ _ _ _ q485 q385 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q487 := Oom.fuse_both _ _ _ _ _ _ q486 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q488 := Oom.fuse_pos _ _ _ _ _ _ q487 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q484 (Oom.FM.Forward.toHolds _ _ q429)
                               let q489 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q335 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q14 (Oom.dot (Int.negSucc 9999999999999999999999) q12 Oom.dotZ)))
                               have q490 := Oom.FM.Forward.constImp (Oom.Miss false q489) _ q488
                               have q491 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q492 := Oom.fuse_cancel _ _ _ _ _ _ q491 q12 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q493 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q494 := Oom.fuse_both _ _ _ _ _ _ q492 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q493
                               have q495 := Oom.fuse_pos _ _ _ _ _ _ q494 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q119
                               have q496 := Oom.fuse_right _ _ _ _ _ _ q7 q12 (Int.negSucc 9999999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                               have q497 := Oom.fuse_cancel _ _ _ _ _ _ q496 q384 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q498 := Oom.fuse_both _ _ _ _ _ _ q497 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q499 := Oom.fuse_pos _ _ _ _ _ _ q498 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q495 q472
                               have q500 := Oom.FM.Forward.constImp (Oom.Miss false q489) _ q499
                               have q501 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q390 q474 q490 q500)
                               have q502 := Oom.fuse_pos _ _ _ _ _ _ q343 rfl rfl rfl true _ q382 q501
                               have q503 := Oom.fuse_neg _ _ _ _ _ _ q338 rfl rfl rfl false false q502
                               have q504 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                               have q505 := Oom.fuse_right _ _ _ _ _ _ q345 q12 (Int.negSucc 3) (Int.ofNat 1) rfl
                               have q506 := Oom.fuse_left _ _ _ _ _ _ q505 q347 (Int.negSucc 3) (Int.negSucc 0) rfl
                               have q507 := Oom.fuse_cancel _ _ _ _ _ _ q506 q333 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q508 := Oom.fuse_both _ _ _ _ _ _ q507 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q511 := fun (q509 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q347 (Oom.dot (Int.negSucc 0) q353 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                 (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q353 q347 _ _ rfl) q509)
                               have q512 := Oom.fuse_right _ _ _ _ _ _ q2 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q513 := Oom.fuse_left _ _ _ _ _ _ q512 q353 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q514 := Oom.fuse_cancel _ _ _ _ _ _ q513 q347 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q515 := Oom.fuse_both _ _ _ _ _ _ q514 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q516 := Oom.fuse_cancel _ _ _ _ _ _ q7 q12 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q517 := Oom.fuse_cancel _ _ _ _ _ _ q516 q353 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q518 := Oom.fuse_both _ _ _ _ _ _ q517 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q519 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q353 (Oom.dot (Int.negSucc 0) q12 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S)))
                               have q520 := Oom.fuse_pos _ _ _ _ _ _ q518 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q519
                               have q521 := Oom.fuse_neg _ _ _ _ _ _ q515 rfl rfl rfl false false q520
                               have q522 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q511 q521)
                               have q523 := Oom.fuse_cancel _ _ _ _ _ _ q516 q347 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q524 := Oom.fuse_both _ _ _ _ _ _ q523 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q525 := Oom.fuse_pos _ _ _ _ _ _ q524 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q522
                               have q526 := Oom.fuse_neg _ _ _ _ _ _ q508 rfl rfl rfl false false q525
                               have q527 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q333 (Oom.dot (Int.negSucc 3) q347 Oom.dotZ)))) _ q504 q526
                               have q528 := Oom.fuse_right _ _ _ _ _ _ q7 q12 (Int.negSucc 3) (Int.negSucc 3) rfl
                               have q529 := Oom.fuse_cancel _ _ _ _ _ _ q528 q333 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q530 := Oom.fuse_both _ _ _ _ _ _ q529 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q531 := Oom.fuse_pos _ _ _ _ _ _ q371 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q119
                               have q532 := Oom.fuse_pos _ _ _ _ _ _ q530 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q531 (Oom.FM.Forward.toHolds _ _ q527)
                               let q533 := Oom.dot (Int.negSucc 9999999999999999999995) q12 Oom.dotZ
                               have q534 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q326 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q14 q533)))) _ q532
                               have q535 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q326 (Oom.dot (Int.negSucc 0) q335 (Oom.dot (Int.ofNat 1) q333 Oom.dotZ))))) (Oom.Miss false q377) _
                                 (@Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul (Binary.pow c.h q206) q209) (Binary.pow 4 q210)) q503 q534
                               have q536 := Oom.fuse_cancel _ _ _ _ _ _ q202 q14 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                               have q537 := Oom.fuse_cancel _ _ _ _ _ _ q536 q326 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q538 := Oom.fuse_both _ _ _ _ _ _ q537 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q539 := Oom.fuse_pos _ _ _ _ _ _ q538 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q535)
                               have q540 := Oom.fuse_neg _ _ _ _ _ _ q332 rfl rfl rfl false false q539
                               have q541 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q328 q540)
                               have q542 := Oom.fuse_pos _ _ _ _ _ _ q284 rfl rfl rfl true _ q323 q541
                               have q543 := Oom.fuse_neg _ _ _ _ _ _ q280 rfl rfl rfl false false q542
                               have q544 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                               have q545 := Oom.fuse_right _ _ _ _ _ _ q544 q12 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                               have q546 := Oom.fuse_cancel _ _ _ _ _ _ q545 q14 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q547 := Oom.fuse_both _ _ _ _ _ _ q546 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q548 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q549 := Oom.fuse_cancel _ _ _ _ _ _ q548 q12 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q550 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q551 := Oom.fuse_both _ _ _ _ _ _ q549 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q550
                               have q552 := Oom.fuse_pos _ _ _ _ _ _ q551 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q119
                               have q553 := Oom.fuse_pos _ _ _ _ _ _ q547 rfl rfl rfl false _ q552 q163
                               have q554 := Oom.fuse_right _ _ _ _ _ _ q7 q14 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                               have q555 := Oom.fuse_cancel _ _ _ _ _ _ q554 q272 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q556 := Oom.fuse_both _ _ _ _ _ _ q555 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q557 := Oom.fuse_pos _ _ _ _ _ _ q556 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q553 q320
                               let q558 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q263 (Oom.dot (Int.negSucc 1000000000000000000999999999999999999) q14 q533))
                               have q559 := Oom.FM.Forward.constImp (Oom.Miss false q558) _ q557
                               have q560 := Oom.fuse_right _ _ _ _ _ _ q7 q12 (Int.negSucc 9999999999999999999995) (Int.negSucc 9999999999999999999995) rfl
                               have q561 := Oom.fuse_right _ _ _ _ _ _ q560 q14 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                               have q562 := Oom.fuse_cancel _ _ _ _ _ _ q561 q271 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q563 := Oom.fuse_both _ _ _ _ _ _ q562 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q564 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996)
                                 (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q565 := Oom.fuse_cancel _ _ _ _ _ _ q564 q12 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q566 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q567 := Oom.fuse_both _ _ _ _ _ _ q565 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q566
                               have q568 := Oom.fuse_pos _ _ _ _ _ _ q567 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q119
                               have q569 := Oom.fuse_both _ _ _ _ _ _ q475 q12 (Int.negSucc 9999999999999999999995) (Int.negSucc 999999999999999999999999999999999999)
                                 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
                               have q570 := Oom.fuse_cancel _ _ _ _ _ _ q569 q14 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q571 := Oom.fuse_both _ _ _ _ _ _ q570 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q572 := Oom.fuse_pos _ _ _ _ _ _ q571 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q568 q163
                               have q573 := Oom.fuse_pos _ _ _ _ _ _ q563 rfl rfl rfl false _ q572 q541
                               have q574 := Oom.FM.Forward.constImp (Oom.Miss false q558) _ q573
                               have q575 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q276 q543 q559 q574)
                               have q576 := Oom.fuse_cancel _ _ _ _ _ _ q202 q14 (Int.ofNat 1000000000000000001000000000000000000) (Int.negSucc 1000000000000000000999999999999999999) rfl
                               have q577 := Oom.fuse_cancel _ _ _ _ _ _ q576 q263 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q578 := Oom.fuse_both _ _ _ _ _ _ q577 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q579 := Oom.fuse_pos _ _ _ _ _ _ q578 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q575
                               have q580 := Oom.fuse_neg _ _ _ _ _ _ q269 rfl rfl rfl false false q579
                               have q581 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q265 q580)
                               have q582 := Oom.fuse_pos _ _ _ _ _ _ q225 rfl rfl rfl true _ q261 q581
                               have q583 := Oom.fuse_neg _ _ _ _ _ _ q221 rfl rfl rfl false false q582
                               have q584 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
                               have q585 := Oom.fuse_right _ _ _ _ _ _ q584 q12 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999) rfl
                               have q586 := Oom.fuse_cancel _ _ _ _ _ _ q585 q14 (Int.negSucc 9) (Int.ofNat 1) rfl
                               have q587 := Oom.fuse_both _ _ _ _ _ _ q586 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q588 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000)
                                 (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q589 := Oom.fuse_cancel _ _ _ _ _ _ q588 q12 (Int.negSucc 9999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q590 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q591 := Oom.fuse_both _ _ _ _ _ _ q589 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q590
                               have q592 := Oom.fuse_pos _ _ _ _ _ _ q591 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q119
                               have q593 := Oom.fuse_pos _ _ _ _ _ _ q587 rfl rfl rfl false _ q592 q163
                               have q596 := fun (q594 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q217 (Oom.dot (Int.negSucc 0) q228 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                 (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q228 q217 _ _ rfl) q594)
                               have q597 := Oom.fuse_right _ _ _ _ _ _ q2 q14 (Int.negSucc 9) (Int.ofNat 10) rfl
                               have q598 := Oom.fuse_left _ _ _ _ _ _ q597 q228 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q599 := Oom.fuse_cancel _ _ _ _ _ _ q598 q217 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q600 := Oom.fuse_both _ _ _ _ _ _ q599 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q603 := fun (q601 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q241 (Oom.dot (Int.negSucc 0) q234 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                 (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q234 q241 _ _ rfl) q601)
                               have q604 := Oom.fuse_cancel _ _ _ _ _ _ q7 q14 (Int.ofNat 10) (Int.negSucc 9) rfl
                               have q605 := Oom.fuse_cancel _ _ _ _ _ _ q604 q234 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q606 := Oom.fuse_both _ _ _ _ _ _ q605 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q607 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                               have q608 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q234 (Oom.dot (Int.negSucc 9) q14 Oom.dotZ))) q607
                               have q609 := Oom.fuse_pos _ _ _ _ _ _ q606 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q608
                               have q610 := Oom.fuse_left _ _ _ _ _ _ q597 q234 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q611 := Oom.fuse_cancel _ _ _ _ _ _ q610 q241 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q612 := Oom.fuse_both _ _ _ _ _ _ q611 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q613 := Oom.fuse_neg _ _ _ _ _ _ q612 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q609
                               have q614 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q603 q613)
                               have q615 := Oom.fuse_cancel _ _ _ _ _ _ q604 q241 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q616 := Oom.fuse_both _ _ _ _ _ _ q615 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q617 := Oom.fuse_pos _ _ _ _ _ _ q616 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q614
                               have q618 := Oom.fuse_left _ _ _ _ _ _ q597 q241 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q619 := Oom.fuse_cancel _ _ _ _ _ _ q618 q228 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q620 := Oom.fuse_both _ _ _ _ _ _ q619 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q621 := Oom.fuse_neg _ _ _ _ _ _ q620 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q617
                               have q622 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q228 (Oom.dot (Int.negSucc 0) q241 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                 (2 ^ c.dH))) q621
                               have q623 := Oom.fuse_cancel _ _ _ _ _ _ q604 q228 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q624 := Oom.fuse_both _ _ _ _ _ _ q623 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q625 := Oom.fuse_pos _ _ _ _ _ _ q624 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q622)
                               have q626 := Oom.fuse_neg _ _ _ _ _ _ q600 rfl rfl rfl false false q625
                               have q627 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q596 q626)
                               have q628 := Oom.fuse_right _ _ _ _ _ _ q7 q14 (Int.negSucc 9) (Int.negSucc 9) rfl
                               have q629 := Oom.fuse_cancel _ _ _ _ _ _ q628 q217 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q630 := Oom.fuse_both _ _ _ _ _ _ q629 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q631 := Oom.fuse_pos _ _ _ _ _ _ q630 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q593 q627
                               have q632 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q187 (Oom.dot (Int.negSucc 1000000000000000000999999999999999989) q14 q533)))) _ q631
                               have q633 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q187 (Oom.dot (Int.negSucc 0) (Oom.L c.E) (Oom.dot (Int.ofNat 1) q217 Oom.dotZ))))) (Oom.Miss false
                                 (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q217 Oom.dotZ))) _ q214 q583 q632
                               have q634 := Oom.fuse_pos _ _ _ _ _ _ q205 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q633)
                               have q635 := Oom.fuse_right _ _ _ _ _ _ q2 q12 (Int.negSucc 999999999999999999999999999) (Int.ofNat 1000000000000000000000000000) rfl
                               let q636 := Oom.V q180
                               have q637 := Oom.fuse_left _ _ _ _ _ _ q635 q636 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q638 := Oom.fuse_cancel _ _ _ _ _ _ q637 q186 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q639 := Oom.fuse_both _ _ _ _ _ _ q638 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q640 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ q180) _ (shield_eq 1000000000)
                               have q641 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000)
                               have q642 := Oom.fuse_right _ _ _ _ _ _ q641 q12 (Int.negSucc 999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                               have q643 := Oom.fuse_left _ _ _ _ _ _ q642 q134 (Int.negSucc 999999999) (Int.negSucc 0) rfl
                               have q644 := Oom.fuse_cancel _ _ _ _ _ _ q643 q636 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q645 := Oom.fuse_both _ _ _ _ _ _ q644 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q646 := Oom.fuse_neg _ _ _ _ _ _ q645 rfl rfl rfl false false q155
                               have q647 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q636 (Oom.dot (Int.negSucc 999999999) q134 Oom.dotZ)))) _ q640 q646
                               have q648 := Oom.fuse_cancel _ _ _ _ _ _ q7 q12 (Int.ofNat 1000000000000000000000000000) (Int.negSucc 999999999999999999999999999) rfl
                               have q649 := Oom.fuse_cancel _ _ _ _ _ _ q648 q636 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q650 := Oom.fuse_both _ _ _ _ _ _ q649 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q651 := Oom.fuse_pos _ _ _ _ _ _ q650 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q647)
                               have q652 := Oom.fuse_neg _ _ _ _ _ _ q639 rfl rfl rfl false false q651
                               have q653 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q186 (Oom.dot (Int.negSucc 0) q636 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q181)) q652
                               have q654 := Oom.fuse_pos _ _ _ _ _ _ q201 rfl rfl rfl true _ q634 (Oom.FM.Forward.toHolds _ _ q653)
                               have q655 := Oom.fuse_neg _ _ _ _ _ _ q196 rfl rfl rfl false false q654
                               have q656 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996)
                                 (Int.ofNat 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q657 := Oom.fuse_cancel _ _ _ _ _ _ q656 q12 (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q658 := @Eq.refl ℤ (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q659 := Oom.fuse_both _ _ _ _ _ _ q657 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q658
                               have q660 := Oom.fuse_pos _ _ _ _ _ _ q659 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q119
                               have q661 := Oom.fuse_both _ _ _ _ _ _ q18 q12 (Int.negSucc 9999999999999999999995) (Int.negSucc 999999999999999999999999999999999999)
                                 (Int.negSucc 1000000000000000000999999999999999990000000000000009999999999999999999995) rfl
                               have q662 := Oom.fuse_cancel _ _ _ _ _ _ q661 q14 (Int.negSucc 1000000000000000000999999999999999989) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q663 := Oom.fuse_both _ _ _ _ _ _ q662 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q664 := Oom.fuse_pos _ _ _ _ _ _ q663 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q660 q163
                               have q665 := Oom.fuse_right _ _ _ _ _ _ q560 q14 (Int.negSucc 1000000000000000000999999999999999989) (Int.negSucc 1000000000000000000999999999999999989) rfl
                               have q666 := Oom.fuse_cancel _ _ _ _ _ _ q665 q187 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q667 := Oom.fuse_both _ _ _ _ _ _ q666 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q668 := Oom.fuse_pos _ _ _ _ _ _ q667 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q664 (Oom.FM.Forward.toHolds _ _ q633)
                               let q669 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q182 (Oom.dot (Int.negSucc 1000000000000000000999999999999999989) q14 (Oom.dot (Int.negSucc 1000009999999999999999999995) q12 Oom.dotZ)))
                               have q670 := Oom.FM.Forward.constImp (Oom.Miss false q669) _ q668
                               have q671 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000)
                                 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                               have q672 := Oom.fuse_cancel _ _ _ _ _ _ q671 q12 (Int.negSucc 999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q673 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               have q674 := Oom.fuse_both _ _ _ _ _ _ q672 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q673
                               have q675 := Oom.fuse_pos _ _ _ _ _ _ q674 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q119
                               have q676 := Oom.fuse_right _ _ _ _ _ _ q7 q12 (Int.negSucc 999999999999999999999999999) (Int.negSucc 999999999999999999999999999) rfl
                               have q677 := Oom.fuse_cancel _ _ _ _ _ _ q676 q186 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q678 := Oom.fuse_both _ _ _ _ _ _ q677 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q679 := Oom.fuse_pos _ _ _ _ _ _ q678 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q675 (Oom.FM.Forward.toHolds _ _ q653)
                               have q680 := Oom.FM.Forward.constImp (Oom.Miss false q669) _ q679
                               have q681 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q192 q655 q670 q680)
                               have q682 := Oom.fuse_cancel _ _ _ _ _ _ q176 q182 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q683 := Oom.fuse_both _ _ _ _ _ _ q682 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q684 := Oom.fuse_pos _ _ _ _ _ _ q683 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q681
                               have q685 := Oom.fuse_left _ _ _ _ _ _ q171 q182 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q686 := Oom.fuse_cancel _ _ _ _ _ _ q685 q166 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q687 := Oom.fuse_both _ _ _ _ _ _ q686 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q688 := Oom.fuse_neg _ _ _ _ _ _ q687 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q684
                               have q689 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q184 q688)
                               have q690 := Oom.fuse_pos _ _ _ _ _ _ q178 rfl rfl rfl true _ Oom.miss_zero q689
                               have q691 := Oom.fuse_neg _ _ _ _ _ _ q174 rfl rfl rfl false false q690
                               have q692 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q169 q691)
                               have q693 := Oom.fuse_pos _ _ _ _ _ _ q17 rfl rfl rfl false _ q164 q692
                               have q695 := fun (q1 : Nat.le (charge c) 0) => Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q4 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _
                                 (Oom.Laws.L_leRow _ _ q1) q11 q693
                               exact Nat.lt_of_not_ge q695)
    have : 0 < n * charge c := by positivity
    have : 0 < l * charge c := by positivity
    rw [add_mul]; omega
  view z := by rw [hw.view, hv.view]; rfl
  ok a b i j h e := hw.ok _ _ _ _ (hv.ok _ _ _ _ h e.1) e.2
  load a b i j p h e := by
    rw [show (append hv hw).jobs a i = serialTest (v.jobs a i.1) (w.jobs _ i.2) from rfl,
      rent_serial, add_mul]
    exact Nat.add_le_add (hv.load _ _ _ _ p h e.1)
      (hw.load _ _ _ _ p (hv.ok _ _ _ _ h e.1) e.2)
  test a z i d x h keys := by
    dsimp only [append]
    rw [audit_serial, hv.test a z i.1 d x h keys.1, Tape.get_join]
    -- If earlier protocol rejects we get zero; if accepts, the appended protocol starts
    -- from valid data.
    by_cases e : v.valid a (s.view z) i.1 (v.tape.get z)
    · rw [← hv.view]
      have ok : t.ok (v.info a i.1) (t.view z) := by
        rw [hv.view]
        exact hv.ok _ _ _ _ h e
      rw [hw.test _ z i.2 d x ok keys.2]
      simp [yes, e]
    · simp [yes, e]
  near := next_near hv hw np lp fits

end Draft

set_option maxHeartbeats 4000000 in
lemma Advance.run (e : Advance s t 0 n) (np : 0 < n) : Run s t n := by
  obtain ⟨v, h⟩ := e
  exact ⟨np, v, { h with near := fun a b x ok => (h.near _ _ x ok).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                             have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                             let q3 := Oom.V c.R
                                                                             have q4 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             let q5 := Oom.V c.S
                                                                             have q6 := Oom.fuse_right _ _ _ _ _ _ q4 q5 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                                             let q7 := Oom.V c.dp
                                                                             have q8 := Oom.fuse_right _ _ _ _ _ _ q6 q7 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                                             let q9 := Oom.V c.dT
                                                                             have q10 := Oom.fuse_right _ _ _ _ _ _ q8 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             let q11 := Oom.V c.h
                                                                             have q12 := Oom.fuse_right _ _ _ _ _ _ q10 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             let q13 := 32 * c.r * c.E
                                                                             let q14 := q13 - n
                                                                             let q15 := Oom.L q14
                                                                             have q16 := Oom.fuse_left _ _ _ _ _ _ q12 q15 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             let q17 := Oom.L (quality c n)
                                                                             have q18 := Oom.fuse_cancel _ _ _ _ _ _ q16 q17 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) rfl
                                                                             have q20 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                             have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q22 := Oom.fuse_cancel _ _ _ _ _ _ q21 q5 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                                             have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q7 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                                             have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 q15 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q27 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                                                                             let q28 := Oom.L q13
                                                                             have q29 := @And.left (Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q15 (Oom.dot 1 q28 Oom.dotZ))) → False) (Oom.Miss false (Oom.dot (-1) Oom.dotU (Oom.dot
                                                                               (-1) q15 Oom.dotZ)) → Oom.Miss true (Oom.dot 0 Oom.dotU (Oom.dot 1 q28 (Oom.dot (-1) (Oom.L n) Oom.dotZ))) → False) (Oom.Laws.L_sub_up _ _ _ (@Eq.refl ℕ q14))
                                                                             have q30 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q13))
                                                                             let q31 := Oom.L c.E
                                                                             have q32 := Oom.fuse_left _ _ _ _ _ _ q12 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             let q33 := Oom.L (32 * c.r)
                                                                             have q34 := Oom.fuse_left _ _ _ _ _ _ q32 q33 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                             have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q28 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                                             have q37 := Oom.fuse_left _ _ _ _ _ _ q21 q5 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                                             have q38 := Oom.fuse_left _ _ _ _ _ _ q37 q7 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                                             have q39 := Oom.fuse_left _ _ _ _ _ _ q38 q9 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q40 := Oom.fuse_left _ _ _ _ _ _ q39 q11 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q41 := Oom.fuse_left _ _ _ _ _ _ q40 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 q33 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                                                                             have q44 := Oom.fuse_cancel _ _ _ _ _ _ q20 q5 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                                             have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 q7 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                                             have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q48 := Oom.fuse_cancel _ _ _ _ _ _ q47 q31 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q50 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.E_eq c))
                                                                             have q51 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                                             have q52 := Oom.fuse_right _ _ _ _ _ _ q51 q7 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                                             have q53 := Oom.fuse_right _ _ _ _ _ _ q52 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q54 := Oom.fuse_right _ _ _ _ _ _ q53 q11 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             let q55 := Oom.L (c.T * c.P)
                                                                             have q56 := Oom.fuse_left _ _ _ _ _ _ q54 q55 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q57 := Oom.fuse_cancel _ _ _ _ _ _ q56 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             let q60 := Oom.L c.P
                                                                             let q61 := Oom.L c.T
                                                                             let q63 := Oom.dot (Int.negSucc 0) q55 Oom.dotZ
                                                                             have q64 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.T * c.P))
                                                                             have q66 := fun (q59 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q55 (Oom.dot (Int.ofNat 1) q60 (Oom.dot
                                                                               (Int.ofNat 1) q61 Oom.dotZ))))) (q62 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q63)) => And.left q64 (@Oom.Order.restore _ _ _ _
                                                                               (@Oom.Order.ins _ q55 _ _ _ (@Oom.Order.step _ _ q61 q60 _ _ rfl) rfl) q59) q62
                                                                             have q67 := Oom.fuse_left _ _ _ _ _ _ q53 q61 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q68 := Oom.fuse_right _ _ _ _ _ _ q67 q11 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q69 := Oom.fuse_left _ _ _ _ _ _ q68 q60 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                             have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 q55 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q72 := Oom.fuse_left _ _ _ _ _ _ q45 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q73 := Oom.fuse_left _ _ _ _ _ _ q72 q61 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                             have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 q60 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q77 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.T_eq c))
                                                                             have q78 := Oom.fuse_right _ _ _ _ _ _ q2 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             let q79 := Oom.L (2 ^ c.dT)
                                                                             have q80 := Oom.fuse_left _ _ _ _ _ _ q78 q79 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 q61 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q83 := Oom.fuse_cancel _ _ _ _ _ _ q20 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 q79 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q86 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q79 (Oom.dot (Int.ofNat 1) q9 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _
                                                                               (@Eq.refl ℕ (2 ^ c.dT)))
                                                                             have q87 := Oom.fuse_pos _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q86
                                                                             have q88 := Oom.fuse_neg _ _ _ _ _ _ q82 rfl rfl rfl false false q87
                                                                             have q89 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q61 (Oom.dot (Int.ofNat 1) q79 Oom.dotZ)))) _ q77 q88
                                                                             have q90 := Oom.fuse_cancel _ _ _ _ _ _ q83 q61 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q92 := Oom.fuse_pos _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q89)
                                                                             have q93 := Oom.fuse_right _ _ _ _ _ _ q52 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             let q94 := 2 ^ c.h
                                                                             let q95 := q94 * c.h
                                                                             let q96 := Oom.L (q95 / c.s ^ 4)
                                                                             have q97 := Oom.fuse_left _ _ _ _ _ _ q93 q96 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                             have q98 := Oom.fuse_cancel _ _ _ _ _ _ q97 q60 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q99 := Oom.fuse_both _ _ _ _ _ _ q98 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             let q101 := Oom.L (c.s ^ 4)
                                                                             let q102 := Oom.L q95
                                                                             let q104 := Oom.dot (Int.negSucc 0) q96 Oom.dotZ
                                                                             have q106 := fun (q100 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q96 (Oom.dot (Int.negSucc 0) q101 (Oom.dot
                                                                               (Int.ofNat 1) q102 Oom.dotZ))))) (q103 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q104)) => And.left (@Oom.Laws.L_div_up q95 _ _ rfl)
                                                                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q96 _ _ _ (@Oom.Order.step _ _ q102 q101 _ _ rfl) rfl) q100) q103
                                                                             have q107 := Oom.fuse_left _ _ _ _ _ _ q93 q102 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q108 := Oom.fuse_left _ _ _ _ _ _ q107 q101 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q109 := Oom.fuse_cancel _ _ _ _ _ _ q108 q96 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q111 := Oom.fuse_left _ _ _ _ _ _ q44 q7 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                                             have q112 := Oom.fuse_left _ _ _ _ _ _ q111 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q113 := Oom.fuse_left _ _ _ _ _ _ q112 q102 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                             have q114 := Oom.fuse_cancel _ _ _ _ _ _ q113 q101 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q115 := Oom.fuse_both _ _ _ _ _ _ q114 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q116 := Oom.fuse_cancel _ _ _ _ _ _ q20 q7 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                                             have q117 := Oom.fuse_cancel _ _ _ _ _ _ q116 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q118 := Oom.fuse_cancel _ _ _ _ _ _ q117 q102 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             let q121 := Oom.L c.h
                                                                             let q122 := Oom.L q94
                                                                             let q124 := Oom.dot (Int.negSucc 0) q102 Oom.dotZ
                                                                             have q126 := fun (q120 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q102 (Oom.dot (Int.ofNat 1) q121 (Oom.dot
                                                                               (Int.ofNat 1) q122 Oom.dotZ))))) (q123 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q124)) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q95))
                                                                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q102 _ _ _ (@Oom.Order.step _ _ q122 q121 _ _ rfl) rfl) q120) q123
                                                                             have q127 := Oom.fuse_right _ _ _ _ _ _ q2 q7 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                                             have q128 := Oom.fuse_right _ _ _ _ _ _ q127 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q129 := Oom.fuse_left _ _ _ _ _ _ q128 q122 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q130 := Oom.fuse_left _ _ _ _ _ _ q129 q121 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                             have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 q102 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q133 := Oom.fuse_left _ _ _ _ _ _ q116 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q134 := Oom.fuse_left _ _ _ _ _ _ q133 q122 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q135 := Oom.fuse_cancel _ _ _ _ _ _ q134 q121 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q136 := Oom.fuse_both _ _ _ _ _ _ q135 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q137 := Oom.fuse_cancel _ _ _ _ _ _ q20 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 q122 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q140 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q122 (Oom.dot (Int.ofNat 1) q11 Oom.dotZ)))
                                                                               (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q94))
                                                                             have q141 := Oom.fuse_pos _ _ _ _ _ _ q139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q140
                                                                             have q142 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.h_eq c))
                                                                             have q143 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                                                             have q144 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                                                                             have q145 := Oom.fuse_right _ _ _ _ _ _ q144 q7 (Int.ofNat 10000) (Int.negSucc 0) rfl
                                                                             let q146 := Oom.L c.p
                                                                             have q147 := Oom.fuse_left _ _ _ _ _ _ q145 q146 (Int.ofNat 10000) (Int.ofNat 1) rfl
                                                                             let q148 := Oom.L (c.p ^ shield 10000)
                                                                             have q149 := Oom.fuse_cancel _ _ _ _ _ _ q147 q148 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q150 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q151 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                                                             have q152 := Oom.fuse_right _ _ _ _ _ _ q2 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             let q153 := Oom.L (2 ^ c.dp)
                                                                             have q154 := Oom.fuse_left _ _ _ _ _ _ q152 q153 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 q146 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q157 := Oom.fuse_cancel _ _ _ _ _ _ q20 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 q153 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q160 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q153 (Oom.dot (Int.ofNat 1) q7 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _
                                                                               (@Eq.refl ℕ (2 ^ c.dp)))
                                                                             have q161 := Oom.fuse_pos _ _ _ _ _ _ q159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q160
                                                                             have q162 := Oom.fuse_neg _ _ _ _ _ _ q156 rfl rfl rfl false false q161
                                                                             have q163 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q146 (Oom.dot
                                                                               (Int.ofNat 1) q153 Oom.dotZ)))) _ q151 q162
                                                                             have q164 := Oom.fuse_cancel _ _ _ _ _ _ q157 q146 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q166 := Oom.fuse_pos _ _ _ _ _ _ q165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q163)
                                                                             have q167 := Oom.fuse_neg _ _ _ _ _ _ q150 rfl rfl rfl false false q166
                                                                             have q168 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                                                                             have q169 := Oom.fuse_right _ _ _ _ _ _ q168 q5 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                                                                             have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 q7 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                                                             have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q172 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
                                                                             have q173 := Oom.fuse_right _ _ _ _ _ _ q172 q3 (Int.negSucc 999999999999999999999999999999999999)
                                                                               (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) rfl
                                                                             have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 q5 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             let q177 := Oom.V (shield 1000000000000000000 * c.R0)
                                                                             have q179 := fun (q176 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3 (Oom.dot (Int.negSucc 0) q177 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                               (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q177 q3 _ _ rfl) q176)
                                                                             have q180 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                                             have q181 := Oom.fuse_left _ _ _ _ _ _ q180 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                             have q182 := Oom.fuse_cancel _ _ _ _ _ _ q181 q177 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q183 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                             have q184 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                               (Int.ofNat 1000000000000000000000000000000000000) q183
                                                                             have q185 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999)
                                                                               (Int.ofNat 0) rfl
                                                                             let q188 := Oom.V (shield 1000000000000000000 * c.M)
                                                                             have q190 := fun (q187 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q188 Oom.dotZ)))) =>
                                                                               Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q188 _ _ _ rfl) q187)
                                                                             have q191 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q192 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                             have q195 := fun (q193 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V
                                                                               (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q193)
                                                                             have q196 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                                             have q197 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ))
                                                                               (And.right q196)
                                                                             have q198 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                                             have q200 := Oom.fuse_pos _ _ _ _ _ _ q199 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q197
                                                                             have q201 := Oom.fuse_left _ _ _ _ _ _ q2 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q202 := Oom.fuse_cancel _ _ _ _ _ _ q201 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ
                                                                               (Int.ofNat 1000000000000000000))
                                                                             have q204 := Oom.fuse_neg _ _ _ _ _ _ q203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q200
                                                                             have q205 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q195 q204)
                                                                             have q206 := Oom.fuse_pos _ _ _ _ _ _ q192 rfl rfl rfl true _ Oom.miss_zero q205
                                                                             have q207 := Oom.fuse_left _ _ _ _ _ _ q180 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                             have q208 := Oom.fuse_cancel _ _ _ _ _ _ q207 q188 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q209 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                                             have q210 := Oom.fuse_both _ _ _ _ _ _ q208 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q209
                                                                             have q211 := Oom.fuse_neg _ _ _ _ _ _ q210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q206
                                                                             have q212 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q188 (Oom.dot (Int.negSucc 999999999999999999)
                                                                               (Oom.V c.M) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q211
                                                                             have q213 := Oom.fuse_cancel _ _ _ _ _ _ q20 q188 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q214 := Oom.fuse_both _ _ _ _ _ _ q213 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999)
                                                                               (Int.ofNat 0) rfl
                                                                             have q215 := Oom.fuse_pos _ _ _ _ _ _ q214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q212)
                                                                             have q216 := Oom.fuse_left _ _ _ _ _ _ q2 q188 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q217 := Oom.fuse_cancel _ _ _ _ _ _ q216 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999)
                                                                               (Int.ofNat 1000000000000000000000000000000000000) q209
                                                                             have q219 := Oom.fuse_neg _ _ _ _ _ _ q218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q215
                                                                             have q220 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q190 q219)
                                                                             have q221 := Oom.fuse_pos _ _ _ _ _ _ q186 rfl rfl rfl true _ Oom.miss_zero q220
                                                                             have q222 := Oom.fuse_neg _ _ _ _ _ _ q184 rfl rfl rfl false false q221
                                                                             have q223 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q177 (Oom.dot (Int.negSucc 999999999999999999)
                                                                               (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q222
                                                                             have q224 := Oom.fuse_cancel _ _ _ _ _ _ q20 q177 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                                               (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                                             have q226 := Oom.fuse_pos _ _ _ _ _ _ q225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q223)
                                                                             have q227 := Oom.fuse_left _ _ _ _ _ _ q2 q177 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q228 := Oom.fuse_cancel _ _ _ _ _ _ q227 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                                               (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q183
                                                                             have q230 := Oom.fuse_neg _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q226
                                                                             have q231 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q179 q230)
                                                                             have q232 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000)
                                                                               (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                             have q233 := Oom.fuse_cancel _ _ _ _ _ _ q232 q3 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q234 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                             have q235 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q234
                                                                             have q236 := Oom.fuse_pos _ _ _ _ _ _ q235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q231
                                                                             let q238 := Oom.V (shield 1000000000000000000 * c.dS)
                                                                             have q240 := fun (q237 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q5 (Oom.dot (Int.negSucc 0) q238 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                               (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q238 q5 _ _ rfl) q237)
                                                                             have q241 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                                             have q242 := Oom.fuse_left _ _ _ _ _ _ q241 q238 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q243 := Oom.fuse_cancel _ _ _ _ _ _ q242 q5 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q244 := Oom.fuse_both _ _ _ _ _ _ q243 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q245 := Oom.fuse_right _ _ _ _ _ _ q180 q3 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                             have q246 := Oom.fuse_left _ _ _ _ _ _ q245 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                             have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 q238 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             let q250 := Oom.V (shield 1000000000000000000 * c.R)
                                                                             have q252 := fun (q249 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q250 Oom.dotZ)))) =>
                                                                               Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q250 _ _ _ rfl) q249)
                                                                             have q253 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                             have q254 := Oom.fuse_left _ _ _ _ _ _ q253 q250 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q255 := Oom.fuse_cancel _ _ _ _ _ _ q254 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q256 := Oom.fuse_both _ _ _ _ _ _ q255 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q257 := Oom.fuse_cancel _ _ _ _ _ _ q20 q3 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                                             have q258 := Oom.fuse_cancel _ _ _ _ _ _ q257 q250 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q259 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q260 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q250 (Oom.dot (Int.negSucc 999999999999999999) q3 Oom.dotZ)))
                                                                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                                             have q261 := Oom.fuse_pos _ _ _ _ _ _ q259 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q260
                                                                             have q262 := Oom.fuse_neg _ _ _ _ _ _ q256 rfl rfl rfl false false q261
                                                                             have q263 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q252 q262)
                                                                             have q264 := Oom.fuse_cancel _ _ _ _ _ _ q257 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q266 := Oom.fuse_pos _ _ _ _ _ _ q265 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q263
                                                                             have q267 := Oom.fuse_neg _ _ _ _ _ _ q248 rfl rfl rfl false false q266
                                                                             have q268 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q238 (Oom.dot (Int.negSucc 999999999999999999)
                                                                               (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q267
                                                                             have q269 := Oom.fuse_cancel _ _ _ _ _ _ q20 q3 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                                             have q270 := Oom.fuse_cancel _ _ _ _ _ _ q269 q238 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q272 := Oom.fuse_pos _ _ _ _ _ _ q271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q268)
                                                                             have q273 := Oom.fuse_neg _ _ _ _ _ _ q244 rfl rfl rfl false false q272
                                                                             have q274 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q240 q273)
                                                                             have q275 := Oom.fuse_pos _ _ _ _ _ _ q175 rfl rfl rfl true _ q236 q274
                                                                             let q277 := Oom.V (shield 1000000000000000000 * c.S)
                                                                             have q279 := fun (q276 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q7 (Oom.dot (Int.negSucc 0) q277 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                               (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q277 q7 _ _ rfl) q276)
                                                                             have q280 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                             have q281 := Oom.fuse_left _ _ _ _ _ _ q280 q277 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q282 := Oom.fuse_cancel _ _ _ _ _ _ q281 q7 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q284 := Oom.fuse_cancel _ _ _ _ _ _ q20 q5 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                                             have q285 := Oom.fuse_cancel _ _ _ _ _ _ q284 q277 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q286 := Oom.fuse_both _ _ _ _ _ _ q285 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q287 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q277 (Oom.dot (Int.negSucc 999999999999999999) q5 Oom.dotZ)))
                                                                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                                             have q288 := Oom.fuse_pos _ _ _ _ _ _ q286 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q287
                                                                             have q289 := Oom.fuse_neg _ _ _ _ _ _ q283 rfl rfl rfl false false q288
                                                                             have q290 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q279 q289)
                                                                             have q291 := Oom.fuse_pos _ _ _ _ _ _ q171 rfl rfl rfl true _ q275 q290
                                                                             have q292 := Oom.fuse_cancel _ _ _ _ _ _ q127 q148 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q293 := Oom.fuse_both _ _ _ _ _ _ q292 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                             have q294 := Oom.fuse_neg _ _ _ _ _ _ q293 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q291
                                                                             let q295 := Oom.dot (Int.negSucc 0) q148 Oom.dotZ
                                                                             have q296 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q148 (Oom.dot (Int.ofNat 10000) q146 Oom.dotZ))))
                                                                               (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q295)) _ q143 q167 q294
                                                                             have q297 := Oom.fuse_cancel _ _ _ _ _ _ q116 q148 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q298 := Oom.fuse_both _ _ _ _ _ _ q297 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q299 := Oom.fuse_pos _ _ _ _ _ _ q298 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q296)
                                                                             have q300 := Oom.fuse_left _ _ _ _ _ _ q127 q148 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q301 := Oom.fuse_cancel _ _ _ _ _ _ q300 q121 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q302 := Oom.fuse_both _ _ _ _ _ _ q301 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q303 := Oom.fuse_neg _ _ _ _ _ _ q302 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q299
                                                                             have q304 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q121 (Oom.dot
                                                                               (Int.ofNat 1) q148 Oom.dotZ)))) _ q142 q303
                                                                             have q305 := Oom.fuse_pos _ _ _ _ _ _ q136 rfl rfl rfl true _ q141 (Oom.FM.Forward.toHolds _ _ q304)
                                                                             have q306 := Oom.fuse_neg _ _ _ _ _ _ q132 rfl rfl rfl false false q305
                                                                             have q307 := Oom.fuse_left _ _ _ _ _ _ q20 q7 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                                             have q308 := Oom.fuse_right _ _ _ _ _ _ q307 q9 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                                             have q309 := Oom.fuse_cancel _ _ _ _ _ _ q308 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q310 := Oom.fuse_both _ _ _ _ _ _ q309 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q311 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                                                                             have q312 := Oom.fuse_both _ _ _ _ _ _ q311 q7 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999)
                                                                               (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                                                             have q313 := Oom.fuse_cancel _ _ _ _ _ _ q312 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q314 := Oom.fuse_both _ _ _ _ _ _ q313 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q315 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                                                                             have q316 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999)
                                                                             have q317 := Oom.fuse_right _ _ _ _ _ _ q315 q5 (Int.negSucc 999999999999999999)
                                                                               (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q316
                                                                             have q318 := Oom.fuse_cancel _ _ _ _ _ _ q317 q7 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q319 := Oom.fuse_both _ _ _ _ _ _ q318 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q320 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000) (Int.ofNat 1)
                                                                             have q321 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999)
                                                                             have q322 := Oom.fuse_right _ _ _ _ _ _ q320 q3 (Int.negSucc 999999999999999999999999999999999999)
                                                                               (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999) q321
                                                                             have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 q5 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                                               (Int.ofNat 0))
                                                                             have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q325 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000)
                                                                               (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                             have q326 := Oom.fuse_cancel _ _ _ _ _ _ q325 q3
                                                                               (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                                               (Int.ofNat 0))
                                                                             have q327 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                             have q328 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q327
                                                                             have q329 := Oom.fuse_pos _ _ _ _ _ _ q328 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q231
                                                                             have q330 := Oom.fuse_pos _ _ _ _ _ _ q324 rfl rfl rfl true _ q329 q274
                                                                             have q331 := Oom.fuse_pos _ _ _ _ _ _ q319 rfl rfl rfl true _ q330 q290
                                                                             let q333 := Oom.V (shield 1000000000000000000 * c.dJ)
                                                                             have q335 := fun (q332 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q9 (Oom.dot (Int.negSucc 0) q333 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                               (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q333 q9 _ _ rfl) q332)
                                                                             have q336 := Oom.fuse_right _ _ _ _ _ _ q2 q7 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                                             have q337 := Oom.fuse_left _ _ _ _ _ _ q336 q333 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q338 := Oom.fuse_cancel _ _ _ _ _ _ q337 q9 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q339 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q340 := Oom.fuse_right _ _ _ _ _ _ q180 q7 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                             have q341 := Oom.fuse_left _ _ _ _ _ _ q340 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                                             have q342 := Oom.fuse_cancel _ _ _ _ _ _ q341 q333 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q343 := Oom.fuse_both _ _ _ _ _ _ q342 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             let q345 := Oom.V (shield 1000000000000000000 * c.dp)
                                                                             have q347 := fun (q344 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) q345 Oom.dotZ)))) =>
                                                                               Oom.Laws.V_le _ _ (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q345 _ _ _ rfl) q344)
                                                                             have q348 := Oom.fuse_right _ _ _ _ _ _ q2 q7 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                             have q349 := Oom.fuse_left _ _ _ _ _ _ q348 q345 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q350 := Oom.fuse_cancel _ _ _ _ _ _ q349 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q351 := Oom.fuse_both _ _ _ _ _ _ q350 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q352 := Oom.fuse_cancel _ _ _ _ _ _ q20 q7 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                                             have q353 := Oom.fuse_cancel _ _ _ _ _ _ q352 q345 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q355 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q345 (Oom.dot (Int.negSucc 999999999999999999) q7 Oom.dotZ)))
                                                                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                                             have q356 := Oom.fuse_pos _ _ _ _ _ _ q354 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q355
                                                                             have q357 := Oom.fuse_neg _ _ _ _ _ _ q351 rfl rfl rfl false false q356
                                                                             have q358 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q347 q357)
                                                                             have q359 := Oom.fuse_cancel _ _ _ _ _ _ q352 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q360 := Oom.fuse_both _ _ _ _ _ _ q359 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q361 := Oom.fuse_pos _ _ _ _ _ _ q360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q358
                                                                             have q362 := Oom.fuse_neg _ _ _ _ _ _ q343 rfl rfl rfl false false q361
                                                                             have q363 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q333 (Oom.dot (Int.negSucc 999999999999999999)
                                                                               (Oom.V c.dJ) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q362
                                                                             have q364 := Oom.fuse_cancel _ _ _ _ _ _ q20 q7 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                                             have q365 := Oom.fuse_cancel _ _ _ _ _ _ q364 q333 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q366 := Oom.fuse_both _ _ _ _ _ _ q365 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q367 := Oom.fuse_pos _ _ _ _ _ _ q366 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q363)
                                                                             have q368 := Oom.fuse_neg _ _ _ _ _ _ q339 rfl rfl rfl false false q367
                                                                             have q369 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q335 q368)
                                                                             have q370 := Oom.fuse_pos _ _ _ _ _ _ q314 rfl rfl rfl true _ q331 q369
                                                                             let q372 := Oom.V (shield 1000000000000000000 * c.dT)
                                                                             have q374 := fun (q371 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) q372 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                                               (Scale.h_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q372 q11 _ _ rfl) q371)
                                                                             have q375 := Oom.fuse_right _ _ _ _ _ _ q2 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                                             have q376 := Oom.fuse_left _ _ _ _ _ _ q375 q372 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q377 := Oom.fuse_cancel _ _ _ _ _ _ q376 q11 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q378 := Oom.fuse_both _ _ _ _ _ _ q377 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q379 := Oom.fuse_cancel _ _ _ _ _ _ q20 q9 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                                             have q380 := Oom.fuse_cancel _ _ _ _ _ _ q379 q372 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q382 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q372 (Oom.dot (Int.negSucc 999999999999999999) q9 Oom.dotZ)))
                                                                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                                             have q383 := Oom.fuse_pos _ _ _ _ _ _ q381 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q382
                                                                             have q384 := Oom.fuse_neg _ _ _ _ _ _ q378 rfl rfl rfl false false q383
                                                                             have q385 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q374 q384)
                                                                             have q386 := Oom.fuse_pos _ _ _ _ _ _ q310 rfl rfl rfl true _ q370 q385
                                                                             have q387 := Oom.fuse_cancel _ _ _ _ _ _ q128 q102 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q388 := Oom.fuse_both _ _ _ _ _ _ q387 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q389 := Oom.fuse_neg _ _ _ _ _ _ q388 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q386
                                                                             have q390 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q126 q306 q389)
                                                                             have q391 := Oom.fuse_pos _ _ _ _ _ _ q119 rfl rfl rfl true _ Oom.miss_zero q390
                                                                             have q392 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                                             have q393 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                                                                             have q394 := Oom.fuse_right _ _ _ _ _ _ q393 q5 (Int.negSucc 3) (Int.ofNat 1) rfl
                                                                             let q395 := Oom.L c.s
                                                                             have q396 := Oom.fuse_left _ _ _ _ _ _ q394 q395 (Int.negSucc 3) (Int.negSucc 0) rfl
                                                                             have q397 := Oom.fuse_cancel _ _ _ _ _ _ q396 q101 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q398 := Oom.fuse_both _ _ _ _ _ _ q397 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             let q400 := Oom.L (2 ^ c.S)
                                                                             have q402 := fun (q399 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q395 (Oom.dot (Int.negSucc 0) q400 Oom.dotZ)))) =>
                                                                               Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q400 q395 _ _ rfl) q399)
                                                                             have q403 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q404 := Oom.fuse_left _ _ _ _ _ _ q403 q400 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q405 := Oom.fuse_cancel _ _ _ _ _ _ q404 q395 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q406 := Oom.fuse_both _ _ _ _ _ _ q405 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q407 := Oom.fuse_cancel _ _ _ _ _ _ q20 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q408 := Oom.fuse_cancel _ _ _ _ _ _ q407 q400 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q409 := Oom.fuse_both _ _ _ _ _ _ q408 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q410 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q400 (Oom.dot (Int.negSucc 0) q5 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _
                                                                               (@Eq.refl ℕ (2 ^ c.S)))
                                                                             have q411 := Oom.fuse_pos _ _ _ _ _ _ q409 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q410
                                                                             have q412 := Oom.fuse_neg _ _ _ _ _ _ q406 rfl rfl rfl false false q411
                                                                             have q413 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q402 q412)
                                                                             have q414 := Oom.fuse_cancel _ _ _ _ _ _ q407 q395 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q415 := Oom.fuse_both _ _ _ _ _ _ q414 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q416 := Oom.fuse_pos _ _ _ _ _ _ q415 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q413
                                                                             have q417 := Oom.fuse_neg _ _ _ _ _ _ q398 rfl rfl rfl false false q416
                                                                             have q418 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q101 (Oom.dot
                                                                               (Int.negSucc 3) q395 Oom.dotZ)))) _ q392 q417
                                                                             have q419 := Oom.fuse_pos _ _ _ _ _ _ q115 rfl rfl rfl true _ q391 (Oom.FM.Forward.toHolds _ _ q418)
                                                                             have q420 := Oom.fuse_neg _ _ _ _ _ _ q110 rfl rfl rfl false false q419
                                                                             have q421 := Oom.fuse_left _ _ _ _ _ _ q20 q5 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                                             have q422 := Oom.fuse_left _ _ _ _ _ _ q421 q7 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                                             have q423 := Oom.fuse_right _ _ _ _ _ _ q422 q9 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                                             have q424 := Oom.fuse_cancel _ _ _ _ _ _ q423 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q425 := Oom.fuse_both _ _ _ _ _ _ q424 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                             have q426 := Oom.fuse_left _ _ _ _ _ _ q311 q5 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                                             have q427 := Oom.fuse_both _ _ _ _ _ _ q426 q7 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999)
                                                                               (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                                                                             have q428 := Oom.fuse_cancel _ _ _ _ _ _ q427 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q429 := Oom.fuse_both _ _ _ _ _ _ q428 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q430 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                                                                             have q431 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999)
                                                                             have q432 := Oom.fuse_right _ _ _ _ _ _ q430 q3 (Int.negSucc 999999999999999999999999999999999999)
                                                                               (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) q431
                                                                             have q433 := Oom.fuse_cancel _ _ _ _ _ _ q432 q5 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ
                                                                               (Int.ofNat 0))
                                                                             have q434 := Oom.fuse_both _ _ _ _ _ _ q433 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q435 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000)
                                                                               (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                             have q436 := Oom.fuse_cancel _ _ _ _ _ _ q435 q3
                                                                               (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                                               (Int.ofNat 0))
                                                                             have q437 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                             have q438 := Oom.fuse_both _ _ _ _ _ _ q436 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q437
                                                                             have q439 := Oom.fuse_pos _ _ _ _ _ _ q438 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q231
                                                                             have q440 := Oom.fuse_pos _ _ _ _ _ _ q434 rfl rfl rfl true _ q439 q274
                                                                             have q441 := Oom.fuse_both _ _ _ _ _ _ q315 q5 (Int.ofNat 4) (Int.negSucc 999999999999999999)
                                                                               (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
                                                                             have q442 := Oom.fuse_cancel _ _ _ _ _ _ q441 q7 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q443 := Oom.fuse_both _ _ _ _ _ _ q442 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q444 := Oom.fuse_pos _ _ _ _ _ _ q443 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q440 q290
                                                                             have q445 := Oom.fuse_pos _ _ _ _ _ _ q429 rfl rfl rfl true _ q444 q369
                                                                             have q446 := Oom.fuse_pos _ _ _ _ _ _ q425 rfl rfl rfl true _ q445 q385
                                                                             have q447 := Oom.fuse_cancel _ _ _ _ _ _ q93 q96 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q448 := Oom.fuse_both _ _ _ _ _ _ q447 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q449 := Oom.fuse_neg _ _ _ _ _ _ q448 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q446
                                                                             have q450 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q106 q420 q449)
                                                                             have q451 := Oom.fuse_cancel _ _ _ _ _ _ q45 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q452 := Oom.fuse_cancel _ _ _ _ _ _ q451 q96 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q453 := Oom.fuse_both _ _ _ _ _ _ q452 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q454 := Oom.fuse_pos _ _ _ _ _ _ q453 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q450
                                                                             have q455 := Oom.fuse_neg _ _ _ _ _ _ q99 rfl rfl rfl false false q454
                                                                             have q456 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q60 (Oom.dot (Int.ofNat 1) q96 Oom.dotZ)))) _
                                                                               (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Scale.P_eq c))) q455
                                                                             have q457 := Oom.fuse_pos _ _ _ _ _ _ q76 rfl rfl rfl true _ q92 (Oom.FM.Forward.toHolds _ _ q456)
                                                                             have q458 := Oom.fuse_neg _ _ _ _ _ _ q71 rfl rfl rfl false false q457
                                                                             have q459 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
                                                                             have q460 := Oom.fuse_left _ _ _ _ _ _ q459 q5 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                                             have q461 := Oom.fuse_both _ _ _ _ _ _ q460 q7 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999)
                                                                               (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                                                                             have q462 := Oom.fuse_cancel _ _ _ _ _ _ q461 q9 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q463 := Oom.fuse_both _ _ _ _ _ _ q462 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                             have q464 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000) (Int.ofNat 1)
                                                                             have q465 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995)
                                                                             have q466 := Oom.fuse_both _ _ _ _ _ _ q464 q5 (Int.ofNat 4) (Int.negSucc 999999999999999999)
                                                                               (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q465
                                                                             have q467 := Oom.fuse_cancel _ _ _ _ _ _ q466 q7 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q468 := Oom.fuse_both _ _ _ _ _ _ q467 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q469 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                                                                             have q470 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999)
                                                                             have q471 := Oom.fuse_right _ _ _ _ _ _ q469 q3 (Int.negSucc 999999999999999999999999999999999999)
                                                                               (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) q470
                                                                             have q472 := Oom.fuse_cancel _ _ _ _ _ _ q471 q5 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ
                                                                               (Int.ofNat 0))
                                                                             have q473 := Oom.fuse_both _ _ _ _ _ _ q472 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q474 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000)
                                                                               (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                             have q475 := Oom.fuse_cancel _ _ _ _ _ _ q474 q3
                                                                               (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                                               (Int.ofNat 0))
                                                                             have q476 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                             have q477 := Oom.fuse_both _ _ _ _ _ _ q475 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q476
                                                                             have q478 := Oom.fuse_pos _ _ _ _ _ _ q477 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q231
                                                                             have q479 := Oom.fuse_pos _ _ _ _ _ _ q473 rfl rfl rfl true _ q478 q274
                                                                             have q480 := Oom.fuse_pos _ _ _ _ _ _ q468 rfl rfl rfl true _ q479 q290
                                                                             have q481 := Oom.fuse_pos _ _ _ _ _ _ q463 rfl rfl rfl true _ q480 q369
                                                                             have q482 := Oom.fuse_both _ _ _ _ _ _ q422 q9 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                                                                             have q483 := Oom.fuse_cancel _ _ _ _ _ _ q482 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q484 := Oom.fuse_both _ _ _ _ _ _ q483 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q485 := Oom.fuse_pos _ _ _ _ _ _ q484 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q481 q385
                                                                             have q486 := Oom.fuse_cancel _ _ _ _ _ _ q54 q55 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q487 := Oom.fuse_both _ _ _ _ _ _ q486 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q488 := Oom.fuse_neg _ _ _ _ _ _ q487 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q485
                                                                             have q489 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q66 q458 q488)
                                                                             have q490 := Oom.fuse_cancel _ _ _ _ _ _ q47 q55 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q491 := Oom.fuse_both _ _ _ _ _ _ q490 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q492 := Oom.fuse_pos _ _ _ _ _ _ q491 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q489
                                                                             have q493 := Oom.fuse_neg _ _ _ _ _ _ q58 rfl rfl rfl false false q492
                                                                             have q494 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q31 (Oom.dot (Int.ofNat 1) q55 Oom.dotZ)))) _ q50 q493
                                                                             have q495 := Oom.fuse_pos _ _ _ _ _ _ q49 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q494)
                                                                             have q496 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (32 * c.r))
                                                                             let q497 := Oom.L c.r
                                                                             have q498 := Oom.fuse_left _ _ _ _ _ _ q4 q497 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q499 := Oom.fuse_left _ _ _ _ _ _ q498 (Oom.L 32) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q500 := Oom.fuse_cancel _ _ _ _ _ _ q499 q33 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q501 := Oom.fuse_both _ _ _ _ _ _ q500 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                                             have q502 := Oom.fuse_left _ _ _ _ _ _ q20 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q503 := Oom.fuse_left _ _ _ _ _ _ q502 q497 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q504 := Oom.fuse_cancel _ _ _ _ _ _ q503 (Oom.L 32) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q505 := Oom.fuse_both _ _ _ _ _ _ q504 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q506 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r_eq c))
                                                                             let q507 := Oom.L (2 ^ c.R)
                                                                             have q508 := Oom.fuse_left _ _ _ _ _ _ q4 q507 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q509 := Oom.fuse_cancel _ _ _ _ _ _ q508 q497 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q510 := Oom.fuse_both _ _ _ _ _ _ q509 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q511 := Oom.fuse_cancel _ _ _ _ _ _ q21 q507 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q512 := Oom.fuse_both _ _ _ _ _ _ q511 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q513 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q507 (Oom.dot (Int.ofNat 1) q3 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _
                                                                               (@Eq.refl ℕ (2 ^ c.R)))
                                                                             have q514 := Oom.fuse_pos _ _ _ _ _ _ q512 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q513
                                                                             have q515 := Oom.fuse_neg _ _ _ _ _ _ q510 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q514
                                                                             have q516 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q497 (Oom.dot
                                                                               (Int.ofNat 1) q507 Oom.dotZ)))) _ q506 q515
                                                                             have q517 := Oom.fuse_cancel _ _ _ _ _ _ q21 q497 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q518 := Oom.fuse_both _ _ _ _ _ _ q517 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q519 := Oom.fuse_pos _ _ _ _ _ _ q518 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q516)
                                                                             have q520 := Oom.fuse_pos _ _ _ _ _ _ q505 rfl rfl rfl true _ q519 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 32 rfl 5 (@Eq.refl Bool true)))
                                                                             have q521 := Oom.fuse_neg _ _ _ _ _ _ q501 rfl rfl rfl false false q520
                                                                             have q522 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000006)
                                                                             have q523 := Oom.fuse_cancel _ _ _ _ _ _ q522 q3 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q524 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000005)
                                                                             have q525 := Oom.fuse_both _ _ _ _ _ _ q523 Oom.dotU (Int.negSucc 5) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q524
                                                                             have q526 := Oom.fuse_pos _ _ _ _ _ _ q525 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q231
                                                                             have q527 := Oom.fuse_cancel _ _ _ _ _ _ q4 q33 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q528 := Oom.fuse_both _ _ _ _ _ _ q527 Oom.dotU (Int.negSucc 0) (Int.ofNat 5) (Int.negSucc 5) rfl
                                                                             have q529 := Oom.fuse_neg _ _ _ _ _ _ q528 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q526
                                                                             have q530 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q33 (Oom.dot (Int.ofNat 1) (Oom.L 32) (Oom.dot
                                                                               (Int.ofNat 1) q497 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q33 Oom.dotZ))) _ (And.left q496) q521 q529
                                                                             have q531 := Oom.fuse_pos _ _ _ _ _ _ q43 rfl rfl rfl true _ q495 (Oom.FM.Forward.toHolds _ _ q530)
                                                                             have q532 := Oom.fuse_neg _ _ _ _ _ _ q36 rfl rfl rfl false false q531
                                                                             have q533 := Oom.fuse_left _ _ _ _ _ _ q502 q5 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                                             have q534 := Oom.fuse_left _ _ _ _ _ _ q533 q7 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                                             have q535 := Oom.fuse_both _ _ _ _ _ _ q534 q9 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ
                                                                               (Int.negSucc 1000000000000000000))
                                                                             have q536 := Oom.fuse_cancel _ _ _ _ _ _ q535 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q537 := Oom.fuse_both _ _ _ _ _ _ q536 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) rfl
                                                                             have q538 := Oom.fuse_left _ _ _ _ _ _ q459 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q539 := Oom.fuse_left _ _ _ _ _ _ q538 q5 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                                             have q540 := Oom.fuse_both _ _ _ _ _ _ q539 q7 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999)
                                                                               (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                                                                             have q541 := Oom.fuse_cancel _ _ _ _ _ _ q540 q9 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q542 := Oom.fuse_both _ _ _ _ _ _ q541 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) rfl
                                                                             have q543 := Oom.fuse_left _ _ _ _ _ _ q464 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q544 := Oom.fuse_both _ _ _ _ _ _ q543 q5 (Int.ofNat 4) (Int.negSucc 999999999999999999)
                                                                               (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q465
                                                                             have q545 := Oom.fuse_cancel _ _ _ _ _ _ q544 q7 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q546 := Oom.fuse_both _ _ _ _ _ _ q545 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                                                             have q547 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996) (Int.ofNat 3)
                                                                             have q548 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000)
                                                                             have q549 := Oom.fuse_both _ _ _ _ _ _ q547 q3 (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999)
                                                                               (Int.negSucc 333333333333333333666666666666666666666666666666669999999999999999999998666666666666666666666666666666666666) q548
                                                                             have q550 := Oom.fuse_cancel _ _ _ _ _ _ q549 q5 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ
                                                                               (Int.ofNat 0))
                                                                             have q551 := Oom.fuse_both _ _ _ _ _ _ q550 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 5))
                                                                             have q552 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 333333333333333333666666666666666666666666666666669999999999999999999998666666666666666666666666666666666667)
                                                                               (Int.ofNat 333333333333333333666666666666666666666666666666669999999999999999999998666666666666666666666666666666666667000000000000000000000000000000000000000000000000000002)
                                                                             have q553 := Oom.fuse_cancel _ _ _ _ _ _ q552 q3
                                                                               (Int.negSucc 333333333333333333666666666666666666666666666666669999999999999999999998666666666666666666666666666666666666) (Int.ofNat 1) (@Eq.refl ℤ
                                                                               (Int.ofNat 0))
                                                                             have q554 := @Eq.refl ℤ (Int.negSucc 333333333333333333666666666666666666666666666666669999999999999999999998666666666666666666666666666666666667000000000000000000000000000000000000000000000000000001)
                                                                             have q555 := Oom.fuse_both _ _ _ _ _ _ q553 Oom.dotU (Int.negSucc 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q554
                                                                             have q556 := Oom.fuse_pos _ _ _ _ _ _ q555 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q231
                                                                             have q557 := Oom.fuse_pos _ _ _ _ _ _ q551 rfl rfl rfl true _ q556 q274
                                                                             have q558 := Oom.fuse_pos _ _ _ _ _ _ q546 rfl rfl rfl true _ q557 q290
                                                                             have q559 := Oom.fuse_pos _ _ _ _ _ _ q542 rfl rfl rfl true _ q558 q369
                                                                             have q560 := Oom.fuse_pos _ _ _ _ _ _ q537 rfl rfl rfl true _ q559 q385
                                                                             have q561 := Oom.fuse_cancel _ _ _ _ _ _ q12 q28 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q562 := Oom.fuse_both _ _ _ _ _ _ q561 Oom.dotU (Int.negSucc 0) (Int.ofNat 5) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                                                                             have q563 := Oom.fuse_neg _ _ _ _ _ _ q562 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q560
                                                                             have q564 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q28 (Oom.dot (Int.ofNat 1) q33 (Oom.dot
                                                                               (Int.ofNat 1) q31 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q28 Oom.dotZ))) _ q30 q532 q563
                                                                             have q565 := Oom.fuse_cancel _ _ _ _ _ _ q25 q28 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q566 := Oom.fuse_both _ _ _ _ _ _ q565 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q567 := Oom.fuse_pos _ _ _ _ _ _ q566 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q564)
                                                                             have q568 := Oom.fuse_left _ _ _ _ _ _ q12 q28 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q569 := Oom.fuse_cancel _ _ _ _ _ _ q568 q15 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q570 := Oom.fuse_both _ _ _ _ _ _ q569 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                                                                             have q571 := Oom.fuse_neg _ _ _ _ _ _ q570 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q567
                                                                             have q572 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q15 (Oom.dot (Int.ofNat 1) q28 Oom.dotZ)))) _ q29 q571
                                                                             have q573 := Oom.fuse_pos _ _ _ _ _ _ q27 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q572)
                                                                             have q574 := Oom.fuse_neg _ _ _ _ _ _ q19 rfl rfl rfl false false q573
                                                                             have q575 := Oom.fuse_cancel _ _ _ _ _ _ q20 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q576 := Oom.fuse_cancel _ _ _ _ _ _ q575 q5 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                                             have q577 := Oom.fuse_cancel _ _ _ _ _ _ q576 q7 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                                             have q578 := Oom.fuse_cancel _ _ _ _ _ _ q577 q9 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q579 := Oom.fuse_cancel _ _ _ _ _ _ q578 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q580 := Oom.fuse_cancel _ _ _ _ _ _ q579 q17 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q581 := Oom.fuse_both _ _ _ _ _ _ q580 Oom.dotU (Int.ofNat 5) (Int.negSucc 5) (Int.negSucc 0) rfl
                                                                             have q585 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q586 := Oom.fuse_right _ _ _ _ _ _ q585 q5 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                                             have q587 := Oom.fuse_right _ _ _ _ _ _ q586 q7 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                                             have q588 := Oom.fuse_right _ _ _ _ _ _ q587 q9 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                             have q589 := Oom.fuse_right _ _ _ _ _ _ q588 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q590 := Oom.fuse_left _ _ _ _ _ _ q589 (Oom.L (aim c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q591 := Oom.fuse_cancel _ _ _ _ _ _ q590 q17 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q592 := Oom.fuse_both _ _ _ _ _ _ q591 Oom.dotU (Int.ofNat 0) (Int.negSucc 5) (Int.ofNat 6) rfl
                                                                             let q594 := 64 * c.r
                                                                             let q595 := Oom.L (q594 * c.E)
                                                                             have q597 := fun (q593 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (aim c)) (Oom.dot (Int.negSucc 0) q595 Oom.dotZ)))) =>
                                                                               Oom.Laws.L_leRow _ _ (Oom.eq_le _ (aim c) (@Eq.refl ℕ (q594 * c.E))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q595 _ _ _ rfl) q593)
                                                                             have q598 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (q594 * c.E))
                                                                             have q599 := Oom.fuse_left _ _ _ _ _ _ q589 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             let q600 := Oom.L q594
                                                                             have q601 := Oom.fuse_left _ _ _ _ _ _ q599 q600 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q602 := Oom.fuse_cancel _ _ _ _ _ _ q601 q595 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q603 := Oom.fuse_both _ _ _ _ _ _ q602 Oom.dotU (Int.ofNat 0) (Int.negSucc 5) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
                                                                             have q604 := Oom.fuse_left _ _ _ _ _ _ q575 q5 (Int.negSucc 3) (Int.negSucc 3) rfl
                                                                             have q605 := Oom.fuse_left _ _ _ _ _ _ q604 q7 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                                                                             have q606 := Oom.fuse_left _ _ _ _ _ _ q605 q9 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                             have q607 := Oom.fuse_left _ _ _ _ _ _ q606 q11 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                             have q608 := Oom.fuse_left _ _ _ _ _ _ q607 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q609 := Oom.fuse_cancel _ _ _ _ _ _ q608 q600 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q610 := Oom.fuse_both _ _ _ _ _ _ q609 Oom.dotU (Int.ofNat 6) (Int.negSucc 5) (Int.ofNat 0) rfl
                                                                             have q611 := Oom.fuse_cancel _ _ _ _ _ _ q20 q5 (Int.negSucc 3) (Int.ofNat 4) rfl
                                                                             have q612 := Oom.fuse_cancel _ _ _ _ _ _ q611 q7 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                                             have q613 := Oom.fuse_cancel _ _ _ _ _ _ q612 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q614 := Oom.fuse_cancel _ _ _ _ _ _ q613 q11 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q615 := Oom.fuse_cancel _ _ _ _ _ _ q614 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q616 := Oom.fuse_both _ _ _ _ _ _ q615 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q619 := fun (q617 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q31 q63))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                                                               (Scale.E_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q55 q31 _ q63 rfl) q617)
                                                                             have q620 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.ofNat 4) (Int.negSucc 3) rfl
                                                                             have q621 := Oom.fuse_right _ _ _ _ _ _ q620 q7 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                                             have q622 := Oom.fuse_right _ _ _ _ _ _ q621 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q623 := Oom.fuse_right _ _ _ _ _ _ q622 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                             have q624 := Oom.fuse_left _ _ _ _ _ _ q623 q55 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q625 := Oom.fuse_cancel _ _ _ _ _ _ q624 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q626 := Oom.fuse_both _ _ _ _ _ _ q625 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q631 := fun (q627 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q55 (Oom.dot (Int.negSucc 0) q60 (Oom.dot
                                                                               (Int.negSucc 0) q61 Oom.dotZ))))) (q628 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q61 Oom.dotZ))) (q629 : Oom.Miss false
                                                                               (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q60 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                                               (@Oom.Order.ins _ q55 _ _ _ (@Oom.Order.step _ _ q61 q60 _ _ rfl) rfl) q627) q628 q629
                                                                             have q632 := Oom.fuse_left _ _ _ _ _ _ q622 q61 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q633 := Oom.fuse_right _ _ _ _ _ _ q632 q11 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                             have q634 := Oom.fuse_left _ _ _ _ _ _ q633 q60 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q635 := Oom.fuse_cancel _ _ _ _ _ _ q634 q55 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q636 := Oom.fuse_both _ _ _ _ _ _ q635 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q637 := Oom.fuse_left _ _ _ _ _ _ q612 q9 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q638 := Oom.fuse_left _ _ _ _ _ _ q637 q61 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q639 := Oom.fuse_cancel _ _ _ _ _ _ q638 q11 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q640 := Oom.fuse_cancel _ _ _ _ _ _ q639 q60 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q641 := Oom.fuse_both _ _ _ _ _ _ q640 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q644 := fun (q642 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q61 (Oom.dot (Int.negSucc 0) q79 Oom.dotZ)))) =>
                                                                               Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q79 q61 _ _ rfl) q642)
                                                                             have q645 := Oom.fuse_right _ _ _ _ _ _ q2 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q646 := Oom.fuse_left _ _ _ _ _ _ q645 q79 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q647 := Oom.fuse_cancel _ _ _ _ _ _ q646 q61 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q648 := Oom.fuse_both _ _ _ _ _ _ q647 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q649 := Oom.fuse_cancel _ _ _ _ _ _ q20 q9 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q650 := Oom.fuse_cancel _ _ _ _ _ _ q649 q79 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q651 := Oom.fuse_both _ _ _ _ _ _ q650 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q652 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q79 (Oom.dot (Int.negSucc 0) q9 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _
                                                                               (@Eq.refl ℕ (2 ^ c.dT)))
                                                                             have q653 := Oom.fuse_pos _ _ _ _ _ _ q651 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q652
                                                                             have q654 := Oom.fuse_neg _ _ _ _ _ _ q648 rfl rfl rfl false false q653
                                                                             have q655 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q644 q654)
                                                                             have q656 := Oom.fuse_cancel _ _ _ _ _ _ q649 q61 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q657 := Oom.fuse_both _ _ _ _ _ _ q656 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q658 := Oom.fuse_pos _ _ _ _ _ _ q657 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q655
                                                                             have q661 := fun (q659 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q60 q104))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _
                                                                               (@Scale.P_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q96 q60 _ q104 rfl) q659)
                                                                             have q662 := Oom.fuse_right _ _ _ _ _ _ q621 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q663 := Oom.fuse_left _ _ _ _ _ _ q662 q96 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q664 := Oom.fuse_cancel _ _ _ _ _ _ q663 q60 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q665 := Oom.fuse_both _ _ _ _ _ _ q664 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             let q668 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q101 Oom.dotZ)
                                                                             have q669 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                                                             have q670 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q669)
                                                                             have q671 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q670)
                                                                             have q672 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q669)
                                                                             have q674 := fun (q666 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q96 (Oom.dot (Int.ofNat 1) q101 q124))))
                                                                               (q667 : Oom.Miss false q668) => Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul (Binary.pow c.h q669) q671) (Binary.pow 4 q672) (@Oom.Order.restore _ _ _ _
                                                                               (@Oom.Order.ins _ q96 _ _ _ (@Oom.Order.step _ _ q102 q101 _ q124 rfl) rfl) q666) q667
                                                                             have q675 := Oom.fuse_left _ _ _ _ _ _ q662 q102 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q676 := Oom.fuse_left _ _ _ _ _ _ q675 q101 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                             have q677 := Oom.fuse_cancel _ _ _ _ _ _ q676 q96 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q678 := Oom.fuse_both _ _ _ _ _ _ q677 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q679 := Oom.fuse_left _ _ _ _ _ _ q611 q7 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                                                                             have q680 := Oom.fuse_left _ _ _ _ _ _ q679 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q681 := Oom.fuse_left _ _ _ _ _ _ q680 q102 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q682 := Oom.fuse_cancel _ _ _ _ _ _ q681 q101 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q683 := Oom.fuse_both _ _ _ _ _ _ q682 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q684 := Oom.fuse_cancel _ _ _ _ _ _ q20 q7 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                                                             have q685 := Oom.fuse_cancel _ _ _ _ _ _ q684 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q686 := Oom.fuse_cancel _ _ _ _ _ _ q685 q102 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q687 := Oom.fuse_both _ _ _ _ _ _ q686 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             let q689 := Oom.dot (Int.negSucc 0) q122 Oom.dotZ
                                                                             have q693 := fun (q688 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q102 (Oom.dot (Int.negSucc 0) q121 q689)))) (q690 : Oom.Miss false
                                                                               (Oom.dot (Int.negSucc 0) Oom.dotU q689)) (q691 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q121 Oom.dotZ))) =>
                                                                               Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q102 _ _ _ (@Oom.Order.step _ _ q122 q121 _ q689 rfl) rfl) q688) q690 q691
                                                                             have q694 := Oom.fuse_right _ _ _ _ _ _ q2 q7 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                                                             have q695 := Oom.fuse_right _ _ _ _ _ _ q694 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q696 := Oom.fuse_left _ _ _ _ _ _ q695 q122 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q697 := Oom.fuse_left _ _ _ _ _ _ q696 q121 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q698 := Oom.fuse_cancel _ _ _ _ _ _ q697 q102 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q699 := Oom.fuse_both _ _ _ _ _ _ q698 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q700 := Oom.fuse_left _ _ _ _ _ _ q684 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q701 := Oom.fuse_left _ _ _ _ _ _ q700 q122 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q702 := Oom.fuse_cancel _ _ _ _ _ _ q701 q121 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q703 := Oom.fuse_both _ _ _ _ _ _ q702 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q704 := Oom.fuse_cancel _ _ _ _ _ _ q20 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q705 := Oom.fuse_cancel _ _ _ _ _ _ q704 q122 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q706 := Oom.fuse_both _ _ _ _ _ _ q705 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q707 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q122 (Oom.dot (Int.negSucc 0) q11 Oom.dotZ)))
                                                                               (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q94))
                                                                             have q708 := Oom.fuse_pos _ _ _ _ _ _ q706 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q707
                                                                             have q711 := fun (q709 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q121 q295))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                                                               (Scale.h_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q148 q121 _ q295 rfl) q709)
                                                                             have q712 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                                                             have q713 := Oom.fuse_right _ _ _ _ _ _ q144 q7 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                                                             have q714 := Oom.fuse_left _ _ _ _ _ _ q713 q146 (Int.negSucc 9999) (Int.negSucc 0) rfl
                                                                             have q715 := Oom.fuse_cancel _ _ _ _ _ _ q714 q148 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q716 := Oom.fuse_both _ _ _ _ _ _ q715 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q719 := fun (q717 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q146 (Oom.dot (Int.negSucc 0) q153 Oom.dotZ)))) =>
                                                                               Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q153 q146 _ _ rfl) q717)
                                                                             have q720 := Oom.fuse_right _ _ _ _ _ _ q2 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q721 := Oom.fuse_left _ _ _ _ _ _ q720 q153 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q722 := Oom.fuse_cancel _ _ _ _ _ _ q721 q146 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q723 := Oom.fuse_both _ _ _ _ _ _ q722 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q724 := Oom.fuse_cancel _ _ _ _ _ _ q20 q7 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q725 := Oom.fuse_cancel _ _ _ _ _ _ q724 q153 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q726 := Oom.fuse_both _ _ _ _ _ _ q725 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q727 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q153 (Oom.dot (Int.negSucc 0) q7 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _
                                                                               (@Eq.refl ℕ (2 ^ c.dp)))
                                                                             have q728 := Oom.fuse_pos _ _ _ _ _ _ q726 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q727
                                                                             have q729 := Oom.fuse_neg _ _ _ _ _ _ q723 rfl rfl rfl false false q728
                                                                             have q730 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q719 q729)
                                                                             have q731 := Oom.fuse_cancel _ _ _ _ _ _ q724 q146 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q732 := Oom.fuse_both _ _ _ _ _ _ q731 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q733 := Oom.fuse_pos _ _ _ _ _ _ q732 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q730
                                                                             have q734 := Oom.fuse_neg _ _ _ _ _ _ q716 rfl rfl rfl false false q733
                                                                             have q735 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q148 (Oom.dot
                                                                               (Int.negSucc 9999) q146 Oom.dotZ)))) _ q712 q734
                                                                             have q736 := Oom.fuse_cancel _ _ _ _ _ _ q684 q148 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q737 := Oom.fuse_both _ _ _ _ _ _ q736 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q738 := Oom.fuse_pos _ _ _ _ _ _ q737 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q735)
                                                                             have q739 := Oom.fuse_left _ _ _ _ _ _ q694 q148 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q740 := Oom.fuse_cancel _ _ _ _ _ _ q739 q121 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q741 := Oom.fuse_both _ _ _ _ _ _ q740 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q742 := Oom.fuse_neg _ _ _ _ _ _ q741 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q738
                                                                             have q743 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q711 q742)
                                                                             have q744 := Oom.fuse_pos _ _ _ _ _ _ q703 rfl rfl rfl true _ q708 q743
                                                                             have q745 := Oom.fuse_neg _ _ _ _ _ _ q699 rfl rfl rfl false false q744
                                                                             have q746 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                                             have q747 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                             have q748 := Oom.fuse_right _ _ _ _ _ _ q746 q5 (Int.negSucc 999999999999999999)
                                                                               (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q747
                                                                             have q749 := Oom.fuse_cancel _ _ _ _ _ _ q748 q7 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q750 := Oom.fuse_both _ _ _ _ _ _ q749 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q751 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                                             have q752 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                             have q753 := Oom.fuse_right _ _ _ _ _ _ q751 q3 (Int.negSucc 999999999999999999999999999999999999)
                                                                               (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q752
                                                                             have q754 := Oom.fuse_cancel _ _ _ _ _ _ q753 q5 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                                               (Int.ofNat 0))
                                                                             have q755 := Oom.fuse_both _ _ _ _ _ _ q754 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q756 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                               (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                             have q757 := Oom.fuse_cancel _ _ _ _ _ _ q756 q3
                                                                               (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                                               (Int.ofNat 0))
                                                                             have q758 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                             have q759 := Oom.fuse_both _ _ _ _ _ _ q757 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q758
                                                                             have q760 := Oom.fuse_pos _ _ _ _ _ _ q759 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q231
                                                                             have q761 := Oom.fuse_pos _ _ _ _ _ _ q755 rfl rfl rfl false _ q760 q274
                                                                             have q762 := Oom.fuse_pos _ _ _ _ _ _ q750 rfl rfl rfl false _ q761 q290
                                                                             have q763 := Oom.fuse_right _ _ _ _ _ _ q311 q7 (Int.negSucc 999999999999999999999999999999999999)
                                                                               (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                                             have q764 := Oom.fuse_cancel _ _ _ _ _ _ q763 q9 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q765 := Oom.fuse_both _ _ _ _ _ _ q764 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q766 := Oom.fuse_pos _ _ _ _ _ _ q765 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q762 q369
                                                                             have q767 := Oom.fuse_right _ _ _ _ _ _ q20 q9 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                                                             have q768 := Oom.fuse_cancel _ _ _ _ _ _ q767 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q769 := Oom.fuse_both _ _ _ _ _ _ q768 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q770 := Oom.fuse_pos _ _ _ _ _ _ q769 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q766 q385
                                                                             have q771 := Oom.fuse_right _ _ _ _ _ _ q20 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q772 := Oom.fuse_cancel _ _ _ _ _ _ q771 q122 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q773 := Oom.fuse_both _ _ _ _ _ _ q772 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                             have q774 := Oom.fuse_pos _ _ _ _ _ _ q773 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q770 q707
                                                                             let q775 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q102 (Oom.dot (Int.negSucc 0) q11 (Oom.dot (Int.negSucc 9999) q7 Oom.dotZ)))
                                                                             have q776 := Oom.FM.Forward.constImp (Oom.Miss false q775) _ q774
                                                                             have q777 := Oom.fuse_right _ _ _ _ _ _ q20 q7 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                                             have q778 := Oom.fuse_cancel _ _ _ _ _ _ q777 q121 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q779 := Oom.fuse_both _ _ _ _ _ _ q778 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                             have q780 := Oom.fuse_pos _ _ _ _ _ _ q235 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q231
                                                                             have q781 := Oom.fuse_pos _ _ _ _ _ _ q175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q780 q274
                                                                             have q782 := Oom.fuse_pos _ _ _ _ _ _ q171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q781 q290
                                                                             have q783 := Oom.fuse_pos _ _ _ _ _ _ q779 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q782 q743
                                                                             have q784 := Oom.FM.Forward.constImp (Oom.Miss false q775) _ q783
                                                                             have q785 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q693 q745 q776 q784)
                                                                             have q786 := Oom.fuse_pos _ _ _ _ _ _ q687 rfl rfl rfl true _ Oom.miss_zero q785
                                                                             have q787 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                                                                             have q788 := Oom.fuse_right _ _ _ _ _ _ q393 q5 (Int.ofNat 4) (Int.negSucc 0) rfl
                                                                             have q789 := Oom.fuse_left _ _ _ _ _ _ q788 q395 (Int.ofNat 4) (Int.ofNat 1) rfl
                                                                             have q790 := Oom.fuse_cancel _ _ _ _ _ _ q789 q101 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q791 := Oom.fuse_both _ _ _ _ _ _ q790 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q792 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                                                                             have q793 := Oom.fuse_right _ _ _ _ _ _ q2 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q794 := Oom.fuse_left _ _ _ _ _ _ q793 q400 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q795 := Oom.fuse_cancel _ _ _ _ _ _ q794 q395 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q796 := Oom.fuse_both _ _ _ _ _ _ q795 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q797 := Oom.fuse_cancel _ _ _ _ _ _ q20 q5 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q798 := Oom.fuse_cancel _ _ _ _ _ _ q797 q400 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q799 := Oom.fuse_both _ _ _ _ _ _ q798 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q800 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q400 (Oom.dot (Int.ofNat 1) q5 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _
                                                                               (@Eq.refl ℕ (2 ^ c.S)))
                                                                             have q801 := Oom.fuse_pos _ _ _ _ _ _ q799 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q800
                                                                             have q802 := Oom.fuse_neg _ _ _ _ _ _ q796 rfl rfl rfl false false q801
                                                                             have q803 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q395 (Oom.dot
                                                                               (Int.ofNat 1) q400 Oom.dotZ)))) _ q792 q802
                                                                             have q804 := Oom.fuse_cancel _ _ _ _ _ _ q797 q395 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q805 := Oom.fuse_both _ _ _ _ _ _ q804 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q806 := Oom.fuse_pos _ _ _ _ _ _ q805 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q803)
                                                                             have q807 := Oom.fuse_neg _ _ _ _ _ _ q791 rfl rfl rfl false false q806
                                                                             have q808 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
                                                                             have q809 := Oom.fuse_right _ _ _ _ _ _ q808 q3 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999) rfl
                                                                             have q810 := Oom.fuse_cancel _ _ _ _ _ _ q809 q5 (Int.negSucc 3) (Int.ofNat 1) rfl
                                                                             have q811 := Oom.fuse_both _ _ _ _ _ _ q810 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q812 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000)
                                                                               (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                             have q813 := Oom.fuse_cancel _ _ _ _ _ _ q812 q3 (Int.negSucc 3999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q814 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                             have q815 := Oom.fuse_both _ _ _ _ _ _ q813 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q814
                                                                             have q816 := Oom.fuse_pos _ _ _ _ _ _ q815 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q231
                                                                             have q817 := Oom.fuse_pos _ _ _ _ _ _ q811 rfl rfl rfl true _ q816 q274
                                                                             have q818 := Oom.fuse_cancel _ _ _ _ _ _ q620 q101 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q819 := Oom.fuse_both _ _ _ _ _ _ q818 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                             have q820 := Oom.fuse_neg _ _ _ _ _ _ q819 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q817
                                                                             have q821 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q101 (Oom.dot (Int.ofNat 4) q395 Oom.dotZ))))
                                                                               (Oom.Miss false q668) _ q787 q807 q820
                                                                             have q822 := Oom.fuse_pos _ _ _ _ _ _ q683 rfl rfl rfl true _ q786 (Oom.FM.Forward.toHolds _ _ q821)
                                                                             have q823 := Oom.fuse_neg _ _ _ _ _ _ q678 rfl rfl rfl false false q822
                                                                             have q824 := Oom.fuse_right _ _ _ _ _ _ q20 q5 (Int.negSucc 3) (Int.negSucc 3) rfl
                                                                             have q825 := Oom.fuse_cancel _ _ _ _ _ _ q824 q101 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q826 := Oom.fuse_both _ _ _ _ _ _ q825 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                             have q827 := Oom.fuse_pos _ _ _ _ _ _ q815 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q231
                                                                             have q828 := Oom.fuse_pos _ _ _ _ _ _ q811 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q827 q274
                                                                             have q829 := Oom.fuse_pos _ _ _ _ _ _ q826 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q828 (Oom.FM.Forward.toHolds _ _ q418)
                                                                             let q830 := Oom.dot (Int.negSucc 9999) q7 (Oom.dot (Int.ofNat 4) q5 Oom.dotZ)
                                                                             have q831 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q96 (Oom.dot (Int.negSucc 0) q11 q830)))) _ q829
                                                                             have q832 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q674 q823 q831)
                                                                             have q833 := Oom.fuse_cancel _ _ _ _ _ _ q612 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                             have q834 := Oom.fuse_cancel _ _ _ _ _ _ q833 q96 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q835 := Oom.fuse_both _ _ _ _ _ _ q834 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q836 := Oom.fuse_pos _ _ _ _ _ _ q835 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q832
                                                                             have q837 := Oom.fuse_neg _ _ _ _ _ _ q665 rfl rfl rfl false false q836
                                                                             have q838 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q661 q837)
                                                                             have q839 := Oom.fuse_pos _ _ _ _ _ _ q641 rfl rfl rfl true _ q658 q838
                                                                             have q840 := Oom.fuse_neg _ _ _ _ _ _ q636 rfl rfl rfl false false q839
                                                                             have q841 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                                                                             have q842 := Oom.fuse_right _ _ _ _ _ _ q841 q5 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                                             have q843 := Oom.fuse_cancel _ _ _ _ _ _ q842 q7 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q844 := Oom.fuse_both _ _ _ _ _ _ q843 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q845 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                               (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                                             have q846 := Oom.fuse_cancel _ _ _ _ _ _ q845 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                                               (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q847 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                                             have q848 := Oom.fuse_both _ _ _ _ _ _ q846 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q847
                                                                             have q849 := Oom.fuse_pos _ _ _ _ _ _ q848 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q231
                                                                             have q850 := Oom.fuse_right _ _ _ _ _ _ q746 q3 (Int.negSucc 999999999999999999999999999999999999)
                                                                               (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                                                                             have q851 := Oom.fuse_cancel _ _ _ _ _ _ q850 q5 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q852 := Oom.fuse_both _ _ _ _ _ _ q851 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q853 := Oom.fuse_pos _ _ _ _ _ _ q852 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q849 q274
                                                                             have q854 := Oom.fuse_pos _ _ _ _ _ _ q844 rfl rfl rfl false _ q853 q290
                                                                             have q855 := Oom.fuse_right _ _ _ _ _ _ q20 q7 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                                             have q856 := Oom.fuse_cancel _ _ _ _ _ _ q855 q9 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q857 := Oom.fuse_both _ _ _ _ _ _ q856 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q858 := Oom.fuse_pos _ _ _ _ _ _ q857 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q854 q369
                                                                             have q859 := Oom.fuse_right _ _ _ _ _ _ q20 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q860 := Oom.fuse_cancel _ _ _ _ _ _ q859 q61 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q861 := Oom.fuse_both _ _ _ _ _ _ q860 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                             have q862 := Oom.fuse_pos _ _ _ _ _ _ q861 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q858 q655
                                                                             let q863 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q55 (Oom.dot (Int.negSucc 0) q11 (Oom.dot (Int.negSucc 0) q9 q830)))
                                                                             have q864 := Oom.FM.Forward.constImp (Oom.Miss false q863) _ q862
                                                                             have q865 := Oom.fuse_right _ _ _ _ _ _ q20 q5 (Int.ofNat 4) (Int.ofNat 4) rfl
                                                                             have q866 := Oom.fuse_right _ _ _ _ _ _ q865 q7 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                                                             have q867 := Oom.fuse_right _ _ _ _ _ _ q866 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q868 := Oom.fuse_cancel _ _ _ _ _ _ q867 q60 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q869 := Oom.fuse_both _ _ _ _ _ _ q868 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                             have q870 := Oom.fuse_pos _ _ _ _ _ _ q438 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q231
                                                                             have q871 := Oom.fuse_pos _ _ _ _ _ _ q434 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q870 q274
                                                                             have q872 := Oom.fuse_pos _ _ _ _ _ _ q443 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q871 q290
                                                                             have q873 := Oom.fuse_pos _ _ _ _ _ _ q429 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q872 q369
                                                                             have q874 := Oom.fuse_pos _ _ _ _ _ _ q425 rfl rfl rfl false _ q873 q385
                                                                             have q875 := Oom.fuse_pos _ _ _ _ _ _ q869 rfl rfl rfl false _ q874 q838
                                                                             have q876 := Oom.FM.Forward.constImp (Oom.Miss false q863) _ q875
                                                                             have q877 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q631 q840 q864 q876)
                                                                             have q878 := Oom.fuse_cancel _ _ _ _ _ _ q614 q55 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q879 := Oom.fuse_both _ _ _ _ _ _ q878 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q880 := Oom.fuse_pos _ _ _ _ _ _ q879 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q877
                                                                             have q881 := Oom.fuse_neg _ _ _ _ _ _ q626 rfl rfl rfl false false q880
                                                                             have q882 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q619 q881)
                                                                             have q883 := Oom.fuse_pos _ _ _ _ _ _ q616 rfl rfl rfl true _ Oom.miss_zero q882
                                                                             have q884 := Oom.fuse_left _ _ _ _ _ _ q585 q497 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q885 := Oom.fuse_left _ _ _ _ _ _ q884 (Oom.L 64) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q886 := Oom.fuse_cancel _ _ _ _ _ _ q885 q600 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q887 := Oom.fuse_both _ _ _ _ _ _ q886 Oom.dotU (Int.ofNat 0) (Int.negSucc 5) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
                                                                             have q888 := Oom.fuse_left _ _ _ _ _ _ q20 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q889 := Oom.fuse_left _ _ _ _ _ _ q888 q497 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q890 := Oom.fuse_cancel _ _ _ _ _ _ q889 (Oom.L 64) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q891 := Oom.fuse_both _ _ _ _ _ _ q890 Oom.dotU (Int.ofNat 6) (Int.negSucc 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q894 := fun (q892 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q497 (Oom.dot (Int.negSucc 0) q507 Oom.dotZ)))) =>
                                                                               Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.r_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q507 q497 _ _ rfl) q892)
                                                                             have q895 := Oom.fuse_left _ _ _ _ _ _ q585 q507 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q896 := Oom.fuse_cancel _ _ _ _ _ _ q895 q497 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                             have q897 := Oom.fuse_both _ _ _ _ _ _ q896 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q898 := Oom.fuse_cancel _ _ _ _ _ _ q575 q507 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q899 := Oom.fuse_both _ _ _ _ _ _ q898 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             let q900 := Oom.dot (Int.negSucc 0) q3 Oom.dotZ
                                                                             have q901 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q507 q900)) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R)))
                                                                             have q902 := Oom.fuse_pos _ _ _ _ _ _ q899 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q901
                                                                             have q903 := Oom.fuse_neg _ _ _ _ _ _ q897 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q902
                                                                             have q904 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q894 q903)
                                                                             have q905 := Oom.fuse_cancel _ _ _ _ _ _ q575 q497 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q906 := Oom.fuse_both _ _ _ _ _ _ q905 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                             have q907 := Oom.fuse_pos _ _ _ _ _ _ q906 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q904
                                                                             have q908 := Oom.fuse_pos _ _ _ _ _ _ q891 rfl rfl rfl true _ q907 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 64 rfl 6 (@Eq.refl Bool true)))
                                                                             have q909 := Oom.fuse_neg _ _ _ _ _ _ q887 rfl rfl rfl false false q908
                                                                             have q910 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 7)
                                                                             have q911 := Oom.fuse_cancel _ _ _ _ _ _ q910 (Oom.L 64) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q912 := Oom.fuse_both _ _ _ _ _ _ q911 Oom.dotU (Int.negSucc 0) (Int.negSucc 5) (Int.negSucc 0) rfl
                                                                             have q913 := Oom.fuse_pos _ _ _ _ _ _ q912 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 64 rfl 6
                                                                               (@Eq.refl Bool true)))
                                                                             let q914 := Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1) q600 q900)
                                                                             have q915 := Oom.FM.Forward.constImp (Oom.Miss false q914) _ q913
                                                                             have q916 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000001)
                                                                             have q917 := Oom.fuse_cancel _ _ _ _ _ _ q916 q3 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q918 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000)
                                                                             have q919 := Oom.fuse_both _ _ _ _ _ _ q917 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q918
                                                                             have q920 := Oom.fuse_pos _ _ _ _ _ _ q919 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q231
                                                                             have q921 := Oom.fuse_right _ _ _ _ _ _ q20 q3 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q922 := Oom.fuse_cancel _ _ _ _ _ _ q921 q497 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q923 := Oom.fuse_both _ _ _ _ _ _ q922 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                             have q924 := Oom.fuse_pos _ _ _ _ _ _ q923 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q920 q904
                                                                             have q925 := Oom.FM.Forward.constImp (Oom.Miss false q914) _ q924
                                                                             have q926 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q600 (Oom.dot (Int.negSucc 0) (Oom.L 64) (Oom.dot
                                                                               (Int.negSucc 0) q497 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 64) Oom.dotZ))) (Oom.Miss false (Oom.dot
                                                                               (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q497 Oom.dotZ))) _ (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q594)) q909 q915 q925
                                                                             have q927 := Oom.fuse_pos _ _ _ _ _ _ q610 rfl rfl rfl true _ q883 (Oom.FM.Forward.toHolds _ _ q926)
                                                                             have q928 := Oom.fuse_neg _ _ _ _ _ _ q603 rfl rfl rfl false false q927
                                                                             have q929 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000007)
                                                                             have q930 := Oom.fuse_cancel _ _ _ _ _ _ q929 q3 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q931 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000006)
                                                                             have q932 := Oom.fuse_both _ _ _ _ _ _ q930 Oom.dotU (Int.negSucc 6) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q931
                                                                             have q933 := Oom.fuse_pos _ _ _ _ _ _ q932 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q231
                                                                             have q934 := Oom.fuse_cancel _ _ _ _ _ _ q921 q600 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q935 := Oom.fuse_both _ _ _ _ _ _ q934 Oom.dotU (Int.negSucc 0) (Int.negSucc 5) (Int.negSucc 6) rfl
                                                                             have q936 := Oom.fuse_pos _ _ _ _ _ _ q935 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q933 (Oom.FM.Forward.toHolds _ _ q926)
                                                                             let q937 := Oom.dot (Int.negSucc 5) Oom.dotU (Oom.dot (Int.ofNat 1) q595 (Oom.dot (Int.negSucc 0) q11 (Oom.dot (Int.negSucc 0) q9 (Oom.dot (Int.negSucc 9999) q7
                                                                               (Oom.dot (Int.ofNat 4) q5 q900)))))
                                                                             have q938 := Oom.FM.Forward.constImp (Oom.Miss false q937) _ q936
                                                                             have q939 := Oom.fuse_right _ _ _ _ _ _ q866 q9 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q940 := Oom.fuse_right _ _ _ _ _ _ q939 q11 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q941 := Oom.fuse_cancel _ _ _ _ _ _ q940 q31 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q942 := Oom.fuse_both _ _ _ _ _ _ q941 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                             have q943 := Oom.fuse_pos _ _ _ _ _ _ q477 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q231
                                                                             have q944 := Oom.fuse_pos _ _ _ _ _ _ q473 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q943 q274
                                                                             have q945 := Oom.fuse_pos _ _ _ _ _ _ q468 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q944 q290
                                                                             have q946 := Oom.fuse_pos _ _ _ _ _ _ q463 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q945 q369
                                                                             have q947 := Oom.fuse_pos _ _ _ _ _ _ q484 rfl rfl rfl false _ q946 q385
                                                                             have q948 := Oom.fuse_pos _ _ _ _ _ _ q942 rfl rfl rfl false _ q947 q882
                                                                             have q949 := Oom.FM.Forward.constImp (Oom.Miss false q937) _ q948
                                                                             have q950 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q595 (Oom.dot (Int.negSucc 0) q600 (Oom.dot
                                                                               (Int.negSucc 0) q31 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q600 Oom.dotZ))) (Oom.Miss false (Oom.dot
                                                                               (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q31 Oom.dotZ))) _ q598 q928 q938 q949
                                                                             have q951 := Oom.fuse_cancel _ _ _ _ _ _ q579 q595 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q952 := Oom.fuse_both _ _ _ _ _ _ q951 Oom.dotU (Int.ofNat 6) (Int.negSucc 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q953 := Oom.fuse_pos _ _ _ _ _ _ q952 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q950)
                                                                             have q954 := Oom.fuse_left _ _ _ _ _ _ q589 q595 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                             have q955 := Oom.fuse_cancel _ _ _ _ _ _ q954 (Oom.L (aim c)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q956 := Oom.fuse_both _ _ _ _ _ _ q955 Oom.dotU (Int.ofNat 0) (Int.negSucc 5) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
                                                                             have q957 := Oom.fuse_neg _ _ _ _ _ _ q956 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q953
                                                                             have q958 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q597 q957)
                                                                             have q959 := Oom.fuse_cancel _ _ _ _ _ _ q579 (Oom.L (aim c)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                             have q960 := Oom.fuse_both _ _ _ _ _ _ q959 Oom.dotU (Int.ofNat 6) (Int.negSucc 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                             have q961 := Oom.fuse_pos _ _ _ _ _ _ q960 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q958
                                                                             have q962 := Oom.fuse_neg _ _ _ _ _ _ q592 rfl rfl rfl true true q961
                                                                             have q966 := fun (q1 : Nat.lt (aim c) (quality c n)) => have q584 := (fun (q582 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q17 (Oom.dot
                                                                               (Int.negSucc 0) (Oom.L (aim c)) Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q17 _ _ rfl) q582) :);
                                                                               have q963 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q584 q962) :); have q964 := (Oom.fuse_pos _ _ _ _ _ _ q581 rfl rfl rfl false _
                                                                               (Oom.miss_neg true (Int.negSucc 0) rfl) q963 :); (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q17 (Oom.dot
                                                                                                                                   (Int.ofNat 1) q15 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q574 q964 :)
                                                                             exact Nat.le_of_not_gt q966)) }⟩

/-- Extend run by one expansion step. -/
lemma Run.trans (e : Run s t n) (h : Advance t u n l) (lp : 0 < l) (fits : n + l ≤ c.p) :
    Run s u (n + l) := by
  obtain ⟨np, v, hv⟩ := e
  obtain ⟨w, hw⟩ := h
  exact ⟨by omega, Draft.append hv hw, Draft.append_sound hv hw np lp fits⟩

end OAI.NumberTheory.HeckeWeil.Flats.Press
