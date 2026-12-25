-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Common

/-!
# Operations on guess-and-check finishes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

variable {n w : ℕ}

/-- Truncate or pad a slot array with disabled slots -/
def resize {k : ℕ} (l : ℕ) (x : Fin k → Query n w) (i : Fin l) : Query n w :=
  if h : i.val < k then x ⟨i.val, h⟩ else none

lemma prod_resize {k : ℕ} (l : ℕ) (x : Fin k → Query n w)
    (h : ∀ i : Fin k, ¬ i.val < l → x i = none) :
    ∏ i, valid (resize l x i) = ∏ i, valid (x i) := by
  rcases le_total l k with e | e
  · apply Fintype.prod_of_injective _ (Fin.castLE_injective e)
    · intro i hi
      rw [h i (fun p => hi ⟨⟨_, p⟩, rfl⟩), valid_none]
    · intro i
      rw [resize, dif_pos (i.isLt.trans_le e)]
      rfl
  · symm
    apply Fintype.prod_of_injective _ (Fin.castLE_injective e)
    · intro i hi
      have : ¬ i.val < k := fun p => hi ⟨⟨_, p⟩, rfl⟩
      rw [resize, dif_neg this, valid_none]
    · simp [resize]

variable {I J : Type}

/-- Combine one finish per component, with sign -/
def combine [Fintype I] (s : SignType) (x : I → Finish n w J) : Finish n w (I × J) :=
  (s * ∏ i, (x i).1, fun p => (x p.1).2 p.2)

lemma combine_gates [Fintype I] [Finite J] :
    Gates (fun p : SignType × (I → Finish n w J) => combine p.1 p.2)
      (2 ^ 32 * (1 + Nat.card I)) := by
  unfold combine
  (suffices q0 : (OfNat.ofNat (nat_lit 0) + ((tally fun (i : I) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 65536) * Nat.card I) + OfNat.ofNat (nat_lit 65536) + tally fun (i : I × J) => OfNat.ofNat (nat_lit 0)) ≤ OfNat.ofNat
     (nat_lit 2) ^ OfNat.ofNat (nat_lit 32) * (OfNat.ofNat (nat_lit 1) + Nat.card I) from (by
      rename_i qi1 qi2
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Cost.own (SignType × (I → Finish n w J)) instBusProd
      have q4 := fun (q2 : I) => have q3 := (Cost.eval (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q1) q2 :); (Cost.fst q3 :)
      have q5 := @Cost.lam _ _ _ (@Finite.of_fintype I qi1) _ _ _ _ q4
      have q6 := @Gates.prod_sign _ (@Finite.of_fintype I qi1) Finset.univ
      have q7 := Cost.pair (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q1) (Cost.map q5 q6)
      have q8 := @Finite.instProd _ _ (@Finite.of_fintype I qi1) qi2
      have q11 := fun (q9 : I × J) => have q10 := (Cost.eval (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q1) q9.1 :); (Cost.eval (Cost.snd q10) q9.2 :)
      have q12 := Cost.pair (Cost.map q7 Gates.mul_sign) (@Cost.lam _ _ _ q8 _ _ _ _ q11)
      exact Cost.le q12 q0)); (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1 qi2
                               let q2 := 2 ^ 32 * (1 + Nat.card I)
                               have q3 := @Finite.of_fintype I qi1
                               let q4 := (tally fun (i : I) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 65536) * Nat.card I
                               let q5 := 0 + q4
                               let q6 := q5 + 65536
                               have q7 := @Finite.instProd _ _ q3 qi2
                               let q8 := q6 + tally fun (i : I × J) => OfNat.ofNat (nat_lit 0)
                               let q10 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.card I)) Oom.dotZ
                               let q11 := Oom.dot (Int.negSucc 14) Oom.dotU q10
                               let q13 := Oom.dot (Int.negSucc 0) (Oom.L (Nat.card I)) Oom.dotZ
                               let q14 := Oom.dot (Int.negSucc 0) Oom.dotU q13
                               have q17 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 16)
                               have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 (Oom.L (Nat.card I)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.negSucc 0) (Int.negSucc 14) (Int.negSucc 0) rfl
                               have q23 := fun (q9 : Oom.Miss true q11 → False) (q12 : Oom.Miss false q14 → False) => have q21 := (fun (q16 : Oom.Holds true q11) => have q20 := (Oom.fuse_pos _ _ _ _ _ _ q19 rfl rfl rfl false _
                                 (Oom.miss_neg true (Int.negSucc 0) rfl) q16 :); (q12 q20 :) :); (Oom.pivot _ _ (fun (q15 : Oom.Miss true q11) => q9 q15) q21 :)
                               have q30 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 15)
                               have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L 65536) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.negSucc 30) (Int.ofNat 16) (Int.negSucc 0) rfl
                               have q35 := fun (q24 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ)) → False) (q25 : Oom.Miss true q11 → Oom.Miss true (Oom.dot (Int.negSucc 30) Oom.dotU
                                 (Oom.dot (Int.ofNat 1) (Oom.L 65536) Oom.dotZ)) → False) (q26 : Oom.Miss true q11) => have q28 := (fun (q27 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0)
                                 (Oom.L 65536) Oom.dotZ))) => q24 q27 :); have q34 := (fun (q29 : Oom.Holds false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ))) =>
                                 have q33 := (Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q29 :); (q25 q26 q33 :) :); (Oom.pivot _ _ q28 q34 :)
                               have q36 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 65536) 16 (@Eq.refl Bool true)
                               let q38 := Oom.L q5
                               let q39 := Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q38 q10)
                               have q45 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                               have q46 := Oom.fuse_right _ _ _ _ _ _ q45 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q38 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.negSucc 30) (Int.ofNat 16) (Int.negSucc 14) rfl
                               have q52 := fun (q37 : Oom.Miss false q39 → False) (q40 : Oom.Miss true (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.ofNat 1) q38 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot
                                 (Int.ofNat 1) (Oom.L 65536) Oom.dotZ)) → False) (q41 : Oom.Miss true q11) (q42 : Oom.Miss true (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) Oom.dotZ))) => have q50 := (fun
                                 (q44 : Oom.Holds false q39) => have q49 := (Oom.fuse_pos _ _ _ _ _ _ q48 rfl rfl rfl true _ q41 q44 :); (q40 q49 q42 :) :); (Oom.pivot _ _ (fun (q43 : Oom.Miss false q39) => q37 q43) q50 :)
                               have q53 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
                               have q54 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                               have q55 := Oom.fuse_right _ _ _ _ _ _ q54 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.negSucc 0) rfl
                               let q56 := Oom.L q4
                               have q57 := Oom.fuse_left _ _ _ _ _ _ q55 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 q38 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.ofNat 16) (Int.negSucc 15) rfl
                               have q60 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
                               have q61 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (65536 * Nat.card I))
                               have q62 := Oom.fuse_cancel _ _ _ _ _ _ q54 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q63 := Oom.fuse_left _ _ _ _ _ _ q62 (Oom.L 65536) (Int.ofNat 1) (Int.ofNat 1) rfl
                               let q64 := Oom.L (65536 * Nat.card I)
                               have q65 := Oom.fuse_cancel _ _ _ _ _ _ q63 q64 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q66 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.ofNat 16) (Int.negSucc 15) (@Eq.refl ℤ (Int.negSucc 15))
                               have q67 := Oom.fuse_neg _ _ _ _ _ _ q66 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q45 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                                 (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ q36))
                               have q68 := Oom.fuse_cancel _ _ _ _ _ _ q55 q64 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.negSucc 0) (Int.ofNat 16) (Int.negSucc 16) rfl
                               have q70 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.negSucc 16) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q71 := Oom.fuse_pos _ _ _ _ _ _ q70 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
                               have q72 := Oom.fuse_neg _ _ _ _ _ _ q69 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q71
                               have q73 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q64 (Oom.dot (Int.ofNat 1) (Oom.L 65536) q10)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                                 (Oom.dot (Int.negSucc 0) q64 Oom.dotZ))) _ (And.left q61) q67 q72
                               have q74 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.L (Nat.card I)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 q64 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.negSucc 15) (Int.ofNat 16) (Int.ofNat 0) rfl
                               have q77 := Oom.fuse_pos _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q73)
                               have q78 := Oom.fuse_left _ _ _ _ _ _ q55 q64 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 q56 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 0) (Int.ofNat 16) (Int.negSucc 15) (@Eq.refl ℤ (Int.negSucc 15))
                               have q81 := Oom.fuse_neg _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q77
                               have q82 := @Eq.refl ℕ (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun i => 0))
                               have q83 := Oom.eq_le (tally fun (i : I) => OfNat.ofNat (nat_lit 0)) _ q82
                               have q84 := @Oom.sum_bound I (Fintype.ofFinite I) (fun i => 0)
                               have q85 := @Eq.refl ℕ (Nat.card I * peak fun (i : I) => OfNat.ofNat (nat_lit 0))
                               have q86 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q85))
                               have q88 := Oom.Laws.L_leRow _ _ (peak_le (fun (q87 : I) => Nat.le_refl 0))
                               have q89 := Oom.fuse_left _ _ _ _ _ _ q54 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q90 := Oom.fuse_cancel _ _ _ _ _ _ q89 (Oom.L (peak fun (i : I) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q92 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                               have q94 := Oom.fuse_pos _ _ _ _ _ _ q93 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                               have q95 := Oom.fuse_neg _ _ _ _ _ _ q91 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q94
                               have q96 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : I) => OfNat.ofNat (nat_lit 0))) (Oom.dot (Int.ofNat
                                 (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ q88 q95
                               have q97 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.L (peak fun (i : I) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q99 := Oom.fuse_pos _ _ _ _ _ _ q98 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q96)
                               let q100 := Oom.dot (Int.negSucc (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (Nat.card I * peak fun (i : I) => OfNat.ofNat (nat_lit 0))) Oom.dotZ)
                               have q101 := Oom.FM.Forward.constImp (Oom.Miss false q100) _ q99
                               have q102 := Oom.FM.Forward.lift2 (Oom.Miss false q100) _ _ q86 (@Oom.FM.Forward.trivialImp _) q101
                               have q103 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.L (Nat.card I * peak fun (i : I) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q105 := Oom.fuse_pos _ _ _ _ _ _ q104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q102)
                               have q106 := Oom.fuse_left _ _ _ _ _ _ q54 (Oom.L (Nat.card I * peak fun (i : I) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q107 := Oom.fuse_cancel _ _ _ _ _ _ q106 (@Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun i => 0))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q109 := Oom.fuse_neg _ _ _ _ _ _ q108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q105
                               have q110 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun i => 0))) (Oom.dot (Int.ofNat
                                 (nat_lit 1)) (Oom.L (Nat.card I * peak fun (i : I) => OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q84) q109
                               have q111 := Oom.fuse_cancel _ _ _ _ _ _ q45 (@Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun i => 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q112 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                               have q113 := Oom.fuse_pos _ _ _ _ _ _ q112 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q110)
                               have q114 := Oom.fuse_left _ _ _ _ _ _ q54 (@Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun i => 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 (Oom.L (tally fun (i : I) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q117 := Oom.fuse_neg _ _ _ _ _ _ q116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q113
                               have q118 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : I) => OfNat.ofNat (nat_lit 0))) (@Oom.dot (Int.ofNat 1) (@Oom.L
                                 (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun i => 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q83) q117
                               have q119 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.L (tally fun (i : I) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q120 := Oom.fuse_both _ _ _ _ _ _ q119 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q121 := Oom.fuse_pos _ _ _ _ _ _ q120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q118)
                               have q122 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q56 q10))) _ q121
                               have q123 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q56 (Oom.dot (Int.ofNat 1) q64 Oom.dotZ)))) _ _ (And.right q60) q81 q122
                               have q124 := Oom.fuse_cancel _ _ _ _ _ _ q74 q56 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.negSucc 15) (Int.ofNat 16) (Int.ofNat 0) rfl
                               have q126 := Oom.fuse_pos _ _ _ _ _ _ q125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q123)
                               have q127 := Oom.fuse_neg _ _ _ _ _ _ q59 rfl rfl rfl false false q126
                               have q128 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q129 := Oom.fuse_pos _ _ _ _ _ _ q128 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                               have q130 := Oom.FM.Forward.constImp (Oom.Miss false q39) _ q129
                               have q131 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q38 (Oom.dot (Int.ofNat 1) q56 Oom.dotZ)))) _ _ (And.right q53) q127 q130
                               let q133 := Oom.L q6
                               let q134 := Oom.dot (Int.ofNat 1) q133 Oom.dotZ
                               let q135 := Oom.dot (Int.negSucc 31) Oom.dotU q134
                               have q141 := Oom.fuse_left _ _ _ _ _ _ q45 q38 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q142 := Oom.fuse_cancel _ _ _ _ _ _ q141 q133 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.ofNat 1) (Int.negSucc 31) (Int.negSucc 30) (@Eq.refl ℤ (Int.negSucc 30))
                               have q145 := Oom.fuse_left _ _ _ _ _ _ q45 (Oom.L 65536) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q146 := Oom.fuse_cancel _ _ _ _ _ _ q145 q133 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q147 := Oom.fuse_both _ _ _ _ _ _ q146 Oom.dotU (Int.ofNat 1) (Int.negSucc 31) (Int.negSucc 30) rfl
                               have q151 := fun (q132 : Oom.Miss true q135 → False) (q136 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q133 (Oom.dot (Int.ofNat 1) q38 Oom.dotZ))) → Oom.Miss false (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q133 (Oom.dot (Int.ofNat 1) (Oom.L 65536) Oom.dotZ))) → False) (q137 : Oom.Miss true (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.ofNat 1) q38 Oom.dotZ)))
                                 (q138 : Oom.Miss true (Oom.dot (Int.negSucc 30) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) Oom.dotZ))) => have q149 := (fun (q140 : Oom.Holds true q135) => have q144 := (Oom.fuse_pos _ _ _ _ _ _ q143
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q137 q140 :); have q148 := (Oom.fuse_pos _ _ _ _ _ _ q147 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) false _ q138 q140 :); (q136 q144 q148 :) :); (Oom.pivot _ _ (fun (q139 : Oom.Miss true q135) => q132 q139) q149 :)
                               let q153 := Oom.L q8
                               let q154 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q153 q134)
                               have q159 := Oom.fuse_right _ _ _ _ _ _ q45 q133 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q160 := Oom.fuse_cancel _ _ _ _ _ _ q159 q153 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.negSucc 31) (Int.ofNat 0) (Int.negSucc 31) rfl
                               have q165 := fun (q152 : Oom.Miss false q154 → False) (q155 : Oom.Miss true (Oom.dot (Int.negSucc 31) Oom.dotU (Oom.dot (Int.ofNat 1) q153 Oom.dotZ)) → False) (q156 : Oom.Miss true q135) => have q163 := (fun
                                 (q158 : Oom.Holds false q154) => have q162 := (Oom.fuse_pos _ _ _ _ _ _ q161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q156 q158 :); (q155 q162 :) :);
                                 (Oom.pivot _ _ (fun (q157 : Oom.Miss false q154) => q152 q157) q163 :)
                               have q166 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
                               have q167 := @Eq.refl ℕ (@Finset.sum (I × J) ℕ _ (@Finset.univ (I × J) (Fintype.ofFinite (I × J))) (fun i => 0))
                               have q168 := Oom.eq_le (tally fun (i : I × J) => OfNat.ofNat (nat_lit 0)) _ q167
                               have q169 := @Eq.refl ℕ (Nat.card (I × J) * peak fun (i : I × J) => OfNat.ofNat (nat_lit 0))
                               have q170 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q169))
                               have q172 := Oom.Laws.L_leRow _ _ (peak_le (fun (q171 : I × J) => Nat.le_refl 0))
                               have q173 := Oom.fuse_cancel _ _ _ _ _ _ q89 (Oom.L (peak fun (i : I × J) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q174 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q175 := Oom.fuse_neg _ _ _ _ _ _ q174 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q94
                               have q176 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : I × J) => OfNat.ofNat (nat_lit 0))) (Oom.dot (Int.ofNat
                                 (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ q172 q175
                               have q177 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.L (peak fun (i : I × J) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q179 := Oom.fuse_pos _ _ _ _ _ _ q178 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q176)
                               let q180 := Oom.L (Nat.card (I × J) * peak fun (i : I × J) => OfNat.ofNat (nat_lit 0))
                               let q181 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q180 Oom.dotZ)
                               have q182 := Oom.FM.Forward.constImp (Oom.Miss false q181) _ q179
                               have q183 := Oom.FM.Forward.lift2 (Oom.Miss false q181) _ _ q170 (@Oom.FM.Forward.trivialImp _) q182
                               have q184 := Oom.fuse_cancel _ _ _ _ _ _ q45 q180 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q185 := Oom.fuse_both _ _ _ _ _ _ q184 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                               have q186 := Oom.fuse_pos _ _ _ _ _ _ q185 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q183)
                               have q187 := Oom.fuse_left _ _ _ _ _ _ q54 q180 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q188 := Oom.fuse_cancel _ _ _ _ _ _ q187 (@Oom.L (@Finset.sum (I × J) ℕ _ (@Finset.univ (I × J) (Fintype.ofFinite (I × J))) (fun i => 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q189 := Oom.fuse_both _ _ _ _ _ _ q188 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q190 := Oom.fuse_neg _ _ _ _ _ _ q189 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q186
                               have q191 := @Oom.sum_bound (I × J) (Fintype.ofFinite (I × J)) (fun i => 0)
                               have q192 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (I × J) ℕ _ (@Finset.univ (I × J) (Fintype.ofFinite (I × J))) (fun i => 0)))
                                 (Oom.dot (Int.ofNat 1) q180 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q191) q190
                               have q193 := Oom.fuse_cancel _ _ _ _ _ _ q45 (@Oom.L (@Finset.sum (I × J) ℕ _ (@Finset.univ (I × J) (Fintype.ofFinite (I × J))) (fun i => 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                               have q195 := Oom.fuse_pos _ _ _ _ _ _ q194 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q192)
                               have q196 := Oom.fuse_left _ _ _ _ _ _ q54 (@Oom.L (@Finset.sum (I × J) ℕ _ (@Finset.univ (I × J) (Fintype.ofFinite (I × J))) (fun i => 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 (Oom.L (tally fun (i : I × J) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q199 := Oom.fuse_neg _ _ _ _ _ _ q198 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q195
                               have q200 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : I × J) => OfNat.ofNat (nat_lit 0))) (@Oom.dot (Int.ofNat 1) (@Oom.L
                                 (@Finset.sum (I × J) ℕ _ (@Finset.univ (I × J) (Fintype.ofFinite (I × J))) (fun i => 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q168) q199
                               have q201 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.L (tally fun (i : I × J) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q203 := Oom.fuse_pos _ _ _ _ _ _ q202 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q200)
                               have q204 := Oom.FM.Forward.constImp (Oom.Miss false q154) _ q203
                               have q205 := Oom.FM.Forward.lift2 (Oom.Miss false q154) _ _ (And.left q166) (@Oom.FM.Forward.trivialImp _) q204
                               let q207 := Oom.L q2
                               let q208 := Oom.dot (Int.negSucc 0) q207 Oom.dotZ
                               let q212 := Oom.L (1 + Nat.card I)
                               let q213 := Oom.dot (Int.negSucc 0) q212 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 32)) Oom.dotZ)
                               let q214 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q207 q213)
                               let q217 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q212 Oom.dotZ)
                               have q219 := fun (q211 : Oom.Miss false q214) (q215 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 32)) Oom.dotZ)) :)) (q216 : Oom.Miss false q217) =>
                                 Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q207 _ q213 _ (@Oom.Order.step _ _ _ q212 _ _ rfl) rfl) q211) q215 q216
                               have q220 := Oom.fuse_left _ _ _ _ _ _ q54 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q221 := Oom.fuse_left _ _ _ _ _ _ q220 q212 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q222 := Oom.fuse_cancel _ _ _ _ _ _ q221 q207 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q223 := Oom.fuse_both _ _ _ _ _ _ q222 Oom.dotU (Int.ofNat 0) (Int.negSucc 31) (Int.ofNat 32) rfl
                               have q224 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.V 32) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 32) (Int.negSucc 31) (Int.ofNat 0) rfl
                               have q226 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 31) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 32) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 32)))
                               have q227 := Oom.fuse_pos _ _ _ _ _ _ q225 rfl rfl rfl true _ Oom.miss_zero q226
                               have q228 := Oom.fuse_left _ _ _ _ _ _ q54 (Oom.V 32) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q229 := Oom.fuse_cancel _ _ _ _ _ _ q228 (Oom.L (2 ^ 32) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q230 := Oom.fuse_both _ _ _ _ _ _ q229 Oom.dotU (Int.ofNat 0) (Int.negSucc 31) (Int.ofNat 32) rfl
                               have q231 := Oom.fuse_neg _ _ _ _ _ _ q230 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q227
                               have q232 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 32)) (Oom.dot (Int.negSucc 0) (Oom.V 32) Oom.dotZ))) :) _ (Oom.Laws.L_powTwo_lo _ _
                                 (@Eq.refl ℕ (2 ^ 32 :))) q231
                               have q233 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 32) (Int.negSucc 31) (Int.ofNat 0) rfl
                               have q235 := Oom.fuse_pos _ _ _ _ _ _ q234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q232)
                               have q236 := Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + Nat.card I))
                               have q237 := Oom.fuse_left _ _ _ _ _ _ q54 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q238 := Oom.fuse_cancel _ _ _ _ _ _ q237 q212 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q239 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q240 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q241 := Oom.fuse_both _ _ _ _ _ _ q240 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q242 := Oom.fuse_pos _ _ _ _ _ _ q241 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
                               have q243 := Oom.fuse_neg _ _ _ _ _ _ q239 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q242
                               have q244 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q212 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ (And.left q236) q243
                               have q245 := Oom.fuse_left _ _ _ _ _ _ q45 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q246 := Oom.fuse_cancel _ _ _ _ _ _ q245 q212 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q247 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.ofNat 32) (Int.ofNat 0) (Int.ofNat 32) (@Eq.refl ℤ (Int.ofNat 32))
                               have q248 := Oom.fuse_pos _ _ _ _ _ _ q247 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q235 (Oom.FM.Forward.toHolds _ _ q244)
                               have q249 := Oom.fuse_neg _ _ _ _ _ _ q223 rfl rfl rfl false false q248
                               have q250 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 33)
                               have q251 := Oom.fuse_cancel _ _ _ _ _ _ q250 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.negSucc 0) (Int.negSucc 31) (Int.negSucc 0) rfl
                               have q253 := Oom.fuse_pos _ _ _ _ _ _ q252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q232)
                               let q254 := Oom.dot (Int.negSucc 31) Oom.dotU (Oom.dot (Int.ofNat 1) q207 Oom.dotZ)
                               have q255 := Oom.FM.Forward.constImp (Oom.Miss false q254) _ q253
                               have q256 := Oom.fuse_cancel _ _ _ _ _ _ q45 q212 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q258 := Oom.fuse_pos _ _ _ _ _ _ q257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q244)
                               have q259 := Oom.FM.Forward.constImp (Oom.Miss false q254) _ q258
                               have q260 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q219 q249 q255 q259)
                               have q261 := Oom.fuse_cancel _ _ _ _ _ _ q45 q207 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.ofNat 32) (Int.negSucc 31) (Int.ofNat 0) rfl
                               have q263 := Oom.fuse_pos _ _ _ _ _ _ q262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q260
                               have q264 := Oom.fuse_left _ _ _ _ _ _ q54 q207 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 q153 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 0) (Int.negSucc 31) (Int.ofNat 32) rfl
                               have q267 := Oom.fuse_neg _ _ _ _ _ _ q266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q263
                               have q269 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q6))
                               have q278 := Oom.fuse_left _ _ _ _ _ _ q45 (Oom.L (Nat.card I)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q279 := Oom.fuse_cancel _ _ _ _ _ _ q278 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q280 := Oom.fuse_both _ _ _ _ _ _ q279 Oom.dotU (Int.ofNat 17) (Int.negSucc 31) (Int.negSucc 14) rfl
                               have q284 := fun (q271 : (Oom.Miss false (Oom.dot (Int.negSucc 31) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 32)) Oom.dotZ)) → False :)) (q272 : (Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) (Oom.L (2 ^ 32)) Oom.dotZ)) → Oom.Miss false q14 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 32)) q13)) → False :)) (q273 : Oom.Miss false q14) =>
                                 have q275 := (fun (q274 : (Oom.Miss false (Oom.dot (Int.negSucc 31) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 32)) Oom.dotZ)) :)) => q271 q274 :); have q277 := (Oom.weaken true false (Int.negSucc 14)
                                 (Int.negSucc 0) q13 rfl q273 :); have q283 := (fun (q276 : (Oom.Holds false (Oom.dot (Int.negSucc 31) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 32)) Oom.dotZ)) :)) =>
                                 have q281 := (Oom.fuse_pos _ _ _ _ _ _ q280 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q277 q276 :); (q272 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                                 (@Oom.fuse_cancel _ _ _ _ _ _ q30 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true
                                 (Int.negSucc 0) rfl) q276) q273 q281 :) :); (Oom.pivot _ _ q275 q283 :)
                               let q286 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q212 q13)
                               have q293 := Oom.fuse_right _ _ _ _ _ _ q45 (Oom.L (Nat.card I)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q294 := Oom.fuse_cancel _ _ _ _ _ _ q293 q212 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q295 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q297 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q298 := Oom.fuse_left _ _ _ _ _ _ q297 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q299 := Oom.fuse_cancel _ _ _ _ _ _ q298 q212 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q300 := Oom.fuse_both _ _ _ _ _ _ q299 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
                               have q302 := Oom.fuse_left _ _ _ _ _ _ q293 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q303 := Oom.fuse_cancel _ _ _ _ _ _ q302 q212 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q304 := Oom.fuse_both _ _ _ _ _ _ q303 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
                               have q309 := fun (q285 : Oom.Miss false q286 → False) (q287 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 32)) Oom.dotZ)) → Oom.Miss false q217 → Oom.Miss true
                                 (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q212 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 32)) q10))) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q213) → False :)) (q288 : (Oom.Miss true
                                 (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 32)) Oom.dotZ)) :)) (q289 : Oom.Miss false q14) (q290 : (Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                 (2 ^ 32)) q13)) :)) => have q306 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 17) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 32)) Oom.dotZ :) rfl q288 :); have q307 := (fun (q292 : Oom.Holds false q286) =>
                                 have q296 := (Oom.fuse_pos _ _ _ _ _ _ q295 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q289 q292 :); have q301 := (Oom.fuse_pos _ _ _ _ _ _ q300 rfl rfl rfl true _ q288 q292 :);
                                 have q305 := (Oom.fuse_pos _ _ _ _ _ _ q304 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q290 q292 :); (q287 q306 q296 q301 q305 :) :);
                                 (Oom.pivot _ _ (fun (q291 : Oom.Miss false q286) => q285 q291) q307 :)
                               let q312 := Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q207 q10)
                               have q320 := Oom.fuse_left _ _ _ _ _ _ q45 (Oom.L (Nat.card I)) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q321 := Oom.fuse_right _ _ _ _ _ _ q320 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q322 := Oom.fuse_right _ _ _ _ _ _ q321 q212 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 q207 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
                               have q326 := Oom.fuse_right _ _ _ _ _ _ q45 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q327 := Oom.fuse_right _ _ _ _ _ _ q326 q212 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q328 := Oom.fuse_cancel _ _ _ _ _ _ q327 q207 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q329 := Oom.fuse_both _ _ _ _ _ _ q328 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) rfl
                               have q332 := fun (q310 : (Oom.Miss false q214 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 32)) Oom.dotZ)) → Oom.Miss false q217 → False :))
                                 (q311 : Oom.Miss true q312 → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q208) → False) (q313 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 32)) Oom.dotZ)) :))
                                 (q314 : Oom.Miss false q217) (q315 : (Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q212 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 32)) q10))) :)) (q316 : Oom.Miss true (Oom.dot
                                 (Int.ofNat 17) Oom.dotU q213)) => have q318 := (fun (q317 : Oom.Miss false q214) => q310 q317 q313 q314 :); have q331 := (fun (q319 : Oom.Holds false q214) =>
                                 have q325 := (Oom.fuse_pos _ _ _ _ _ _ q324 rfl rfl rfl true _ q315 q319 :); have q330 := (Oom.fuse_pos _ _ _ _ _ _ q329 rfl rfl rfl true _ q316 q319 :); (q311 q325 q330 :) :); (Oom.pivot _ _ q318 q331 :)
                               let q335 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) q208)
                               have q341 := Oom.fuse_left _ _ _ _ _ _ q45 q207 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q342 := Oom.fuse_cancel _ _ _ _ _ _ q341 (Oom.L 65536) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q343 := Oom.fuse_both _ _ _ _ _ _ q342 Oom.dotU (Int.ofNat 1) (Int.ofNat 16) (Int.ofNat 17) rfl
                               have q346 := fun (q333 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ)) → False) (q334 : Oom.Miss true q312 → Oom.Miss true q335 → False)
                                 (q336 : Oom.Miss true q312) (q337 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q208)) => have q339 := (fun (q338 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0)
                                 (Oom.L 65536) Oom.dotZ))) => q333 q338 :); have q345 := (fun (q340 : Oom.Holds false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ))) =>
                                 have q344 := (Oom.fuse_pos _ _ _ _ _ _ q343 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q337 q340 :); (q334 q336 q344 :) :); (Oom.pivot _ _ q339 q345 :)
                               have q353 := Oom.fuse_left _ _ _ _ _ _ q46 q207 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q354 := Oom.fuse_cancel _ _ _ _ _ _ q353 q38 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q355 := Oom.fuse_both _ _ _ _ _ _ q354 Oom.dotU (Int.ofNat 1) (Int.ofNat 16) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
                               have q359 := fun (q347 : Oom.Miss false q39 → False) (q348 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q38 q208)) → Oom.Miss true q335 → False) (q349 : Oom.Miss true q312)
                                 (q350 : Oom.Miss true q335) => have q357 := (fun (q352 : Oom.Holds false q39) => have q356 := (Oom.fuse_pos _ _ _ _ _ _ q355 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) true _ q349 q352 :); (q348 q356 q350 :) :); (Oom.pivot _ _ (fun (q351 : Oom.Miss false q39) => q347 q351) q357 :)
                               let q361 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q133 q208)
                               have q367 := Oom.fuse_right _ _ _ _ _ _ q45 q207 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q368 := Oom.fuse_left _ _ _ _ _ _ q367 q38 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q369 := Oom.fuse_cancel _ _ _ _ _ _ q368 q133 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q370 := Oom.fuse_both _ _ _ _ _ _ q369 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q372 := Oom.fuse_left _ _ _ _ _ _ q367 (Oom.L 65536) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q373 := Oom.fuse_cancel _ _ _ _ _ _ q372 q133 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q374 := Oom.fuse_both _ _ _ _ _ _ q373 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q378 := fun (q360 : Oom.Miss true q361 → False) (q362 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q133 (Oom.dot (Int.ofNat 1) q38 Oom.dotZ))) → Oom.Miss false (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q133 (Oom.dot (Int.ofNat 1) (Oom.L 65536) Oom.dotZ))) → False) (q363 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q38 q208)))
                                 (q364 : Oom.Miss true q335) => have q376 := (fun (q366 : Oom.Holds true q361) => have q371 := (Oom.fuse_pos _ _ _ _ _ _ q370 rfl rfl rfl false _ q363 q366 :); have q375 := (Oom.fuse_pos _ _ _ _ _ _ q374
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q364 q366 :); (q362 q371 q375 :) :); (Oom.pivot _ _ (fun (q365 : Oom.Miss true q361) => q360 q365) q376 :)
                               have q384 := Oom.fuse_right _ _ _ _ _ _ q341 q133 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q385 := Oom.fuse_cancel _ _ _ _ _ _ q384 q153 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q386 := Oom.fuse_both _ _ _ _ _ _ q385 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q390 := fun (q379 : Oom.Miss false q154 → False) (q380 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q153 q208)) → False) (q381 : Oom.Miss true q361) => have q388 := (fun
                                 (q383 : Oom.Holds false q154) => have q387 := (Oom.fuse_pos _ _ _ _ _ _ q386 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q381 q383 :); (q380 q387 :) :);
                                 (Oom.pivot _ _ (fun (q382 : Oom.Miss false q154) => q379 q382) q388 :)
                               have q395 := fun (q1 : Nat.lt q2 q8) => have q210 := (fun (q206 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q153 q208))) => And.left (Oom.Laws.L_ltRow _ _ q1)
                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q207 q153 _ q208 rfl) q206) :); have q268 := (Oom.combine _ _ _ q165 q205 (Oom.FM.Forward.lift1 _ _ q210 q267) :); have q270 := (Oom.combine _ _ _ q52 q131
                                 (Oom.combine _ _ _ q151 q268 q269) :); have q391 := (Oom.combine _ _ _ q378 (Oom.combine _ _ _ q390 q205 q210) q269 :); have q392 := (Oom.combine _ _ _ q346 q36 (Oom.combine _ _ _ q359 q131 q391) :);
                                 have q393 := (Oom.combine _ _ _ q309 (And.right q236) (Oom.combine _ _ _ q332 q219 q392) :); (Oom.combine _ _ _ q23 (Oom.combine _ _ _ q35 q36 q270) (Oom.combine _ _ _ q284 q232 q393) :)
                               exact Nat.le_of_not_gt q395)

section
variable [Fintype I] [Fintype J]

lemma weight_combine (s : SignType) (x : I → Finish n w J) :
    weight (combine s x) = s * ∏ i, weight (x i) := by
  simp only [weight, combine, SignType.coe_mul, cast_sign_prod, Fintype.prod_prod_type,
    Finset.prod_mul_distrib, mul_assoc]

omit [Fintype J] in
lemma visits_combine [Finite J] (s : SignType) (x : I → Finish n w J) :
    visits (combine s x) = ∑ i, visits (x i) := by
  let := Fintype.ofFinite J
  simp only [visits, pop_eq, combine, Fintype.sum_prod_type]

lemma visits_combine_le (s : SignType) (x : I → Finish n w J) (r : I → ℕ)
    (h : ∀ i, weight (x i) ≠ 0 → visits (x i) ≤ r i)
    (nz : weight (combine s x) ≠ 0) :
    visits (combine s x) ≤ ∑ i, r i := by
  rw [visits_combine]
  rw [weight_combine] at nz
  have := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul nz)
  exact Finset.sum_le_sum fun i hi => h i (this i hi)

lemma sum_weight_combine {K : Type} [Fintype K] [DecidableEq I]
    (s : SignType) (x : I → K → Finish n w J) :
    (∑ u : I → K, weight (combine s (fun i => x i (u i)))) =
      s * ∏ i, ∑ k, weight (x i k) := by
  simp only [weight_combine, ← Finset.mul_sum, Fintype.prod_sum]

end

lemma weight_coeff [Fintype I] (x : Finish n w I) : Coeff 0 (weight x) := by
  refine (Coeff.sign x.1).mul (n := 0) (Coeff.prod_zero ?_)
  intro i
  simp only [valid, Call.eval]
  split
  · exact Coeff.one
  · exact Coeff.zero

section
variable [PairAPI] [Fintype I]

/-- Compact enabled slots to a prefix and fit to the required slot count.
Mask the sign if we'd lose any enabled slots (so zero weights become zero
weights without any visit bound). -/
def squeeze (k : ℕ) (x : Finish n w I) : Finish n w (Fin k) :=
  let packed := pack (fun i => (x.2 i).isSome) x.2
  (if visits x ≤ k then x.1 else 0, resize k packed)

lemma weight_squeeze (k : ℕ) (x : Finish n w I) (h : weight x ≠ 0 → visits x ≤ k) :
    weight (squeeze k x) = weight x := by
  simp only [squeeze, weight] -- also unfolds RHS
  split
  next le =>
    let p : I → Prop := fun i => (x.2 i).isSome
    rw [prod_resize]
    · congr 1
      exact (compact p).symm.prod_comp (fun i => valid (x.2 i))
    · intro i hi
      have : ¬ p ((compact p).symm i) :=
        fun e => hi (((compact_symm p i).mp e).trans_le le)
      exact Option.not_isSome_iff_eq_none.mp this
  next le =>
    rw [SignType.coe_zero, zero_mul]
    exact (not_ne_iff.mp (mt h le)).symm

set_option maxHeartbeats 4000000 in
lemma squeeze_gates (k : ℕ) :
    Gates (squeeze (n := n) (w := w) (I := I) k)
      (2 ^ 32 * compactCost I (Query n w) + 2 ^ 32 * Nat.clog 2 k) := by
  unfold squeeze
  (suffices q0 : (tally fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0) + compactCost I (Query n w) + ((tally fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4096) * Nat.card I * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) (Nat.card I)) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 16) * max (span fun
     (s : Finish n w I) => visits s) (span fun (s : Finish n w I) => k) + OfNat.ofNat (nat_lit 1)) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * width SignType + tally fun (i : Fin k) =>
     if h : i.val < Nat.card I then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)) ≤ OfNat.ofNat (nat_lit 2) ^ OfNat.ofNat (nat_lit 32) * compactCost I (Query n w) + OfNat.ofNat (nat_lit 2) ^ OfNat.ofNat (nat_lit 32) * Nat.clog
     (OfNat.ofNat (nat_lit 2)) k from (by
      rename_i qi1 qi2
      set_option backward.isDefEq.respectTransparency false in
      have q2 := @Cost.snd _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Finish n w I) instBusProd)
      have q4 := fun (q1 : I) => have q3 := (Cost.map (Cost.eval q2 q1) (@Gates.isSome (Call n w) Call.bus) :); (Cost.map q3 Gates.true_eq :)
      have q5 := @Cost.lam _ _ _ (@Finite.of_fintype I qi2) _ _ _ _ q4
      have q6 := @pack_gates _ _ (@Finite.of_fintype I qi2) qi1 _ (@instFinitePinOption _ _ (@Call.bus_pin n w))
      have q8 := fun (q7 : I) => @instFiniteOption _ (@Call.bus_finite n w)
      have q9 := @Finite.instProd _ _ (@Finite.of_fintype SignType instFintypeSignType) (@Pi.finite _ _ (@Finite.of_fintype I qi2) q8)
      have q11 := @Finite.of_fintype I qi2
      have q12 := @Cost.weaken _ _ _ (Fin (Nat.card I) → Query n w) _ instBusForall _ (fun s => s) (@Cost.own (Finish n w I) instBusProd) (fun s => pack (fun i => Option.isSome (s.2 i) = true) s.2)
      have q14 := fun (q10 : I) => have q13 := (Cost.map (Cost.eval (Cost.snd q12) q10) (@Gates.isSome (Call n w) Call.bus) :); (Cost.map q13 Gates.true_eq :)
      have q15 := @Cost.lam _ _ _ (@Finite.of_fintype I qi2) _ _ _ _ q14
      have q16 := @Cost.const (Finish n w I) ℕ instBusNat (Deck.add (Deck.own (Finish n w I)) fun s => pack (fun i => Option.isSome (s.2 i) = true) s.2) k
      have q17 := Cost.map q15 (@pop_gates _ q11)
      have q18 := @Cost.leNat _ _ _ _ (fun s => visits s) _ q9 q17 q16
      have q19 := @Cost.const (Finish n w I) SignType instBusSignType (Deck.add (Deck.own (Finish n w I)) fun s => pack (fun i => Option.isSome (s.2 i) = true) s.2) 0
      have q20 := @Cost.itePin _ _ _ _ _ _ _ _ _ _ _ instFinitePinSignType q18 (Cost.fst q12) q19
      have q23 := @Cost.last (Finish n w I) (Fin (Nat.card I) → Query n w) instBusForall (Deck.own (Finish n w I)) (fun s => pack (fun i => Option.isSome (s.2 i) = true) s.2)
      have q26 := @Cost.const (Finish n w I) (Query n w) instBusOption (Deck.add (Deck.own (Finish n w I)) fun s => pack (fun i => Option.isSome (s.2 i) = true) s.2) none
      have q28 := fun (q21 : Fin k) => have q24 := (fun (q22 : q21.val < Nat.card I) => Cost.eval q23 (⟨q21.val, q22⟩) :); (Cost.staticD _ _ _ _ _ q24 (fun (q25 : ¬q21.val < Nat.card I) => q26) :)
      have q29 := @Cost.lam _ _ _ (@Finite.of_fintype (Fin k) (Fin.fintype k)) _ _ _ _ q28
      have q30 := @Finite.of_fintype (Fin k) (Fin.fintype k)
      have q31 := @Cost.pair (Finish n w I) ((((tally fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4096) * Nat.card I * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat
        (nat_lit 2)) (Nat.card I)) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 16) * max (span fun (s : Finish n w I) => visits s) (span fun (s : Finish n w I) => k) + OfNat.ofNat (nat_lit 1)) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat
        (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * width SignType) : ℕ) :) (((tally fun (i : Fin k) => if h : i.val < Nat.card I then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)) : ℕ) :) SignType (Fin k → Query n w) _ _ (((Deck.add
        (Deck.own (Finish n w I)) fun s => pack (fun i => Option.isSome (s.2 i) = true) s.2) : (Deck (Finish n w I))) :) (((fun s => if visits s ≤ k then s.1 else 0) : (Finish n w I → SignType)) :) (((fun s => resize k ((fun s => pack
        (fun i => Option.isSome (s.2 i) = true) s.2) s)) : (Finish n w I → Fin k → Query n w)) :) q20 q29
      exact Cost.le (Cost.bind (Cost.map (Cost.pair q5 q2) q6) q31) q0))
  unfold visits
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := compactCost I (Option (Call n w))
   let q3 := 2 ^ 32 * q2
   let q4 := 2 ^ 32 * Nat.clog 2 k
   let q5 := q3 + q4
   have q6 := @Finite.of_fintype I qi1
   let q7 := tally fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
   let q8 := q7 + 0
   let q9 := q8 + q2
   let q10 := Nat.clog 2 (Nat.card I)
   let q11 := 4096 * Nat.card I * (1 + q10)
   let q12 := q7 + q11
   let q13 := q12 + 0
   let q14 := span fun (s : SignType × (I → Option (Call n w))) => pop fun (i : I) => Option.isSome (s.2 i) = true
   let q15 := max q14 (span fun (s : SignType × (I → Option (Call n w))) => k)
   let q16 := 16 * q15
   let q17 := q16 + 1
   let q18 := q13 + q17
   let q19 := q18 + (0 + 0)
   let q20 := q19 + 4 * width SignType
   have q21 := @Finite.of_fintype (Fin k) (Fin.fintype k)
   let q22 := tally fun (i : Fin k) => if h : i.val < Nat.card I then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)
   let q23 := q20 + q22
   let q24 := q9 + q23
   have q30 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 500058)
   have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.negSucc 500057) (Int.negSucc 0) rfl
   have q35 := fun (q25 : Oom.Miss true (Oom.dot (Int.negSucc 500057) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q26 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ)) → False) => have q28 := (fun (q27 : Oom.Miss true (Oom.dot (Int.negSucc 500057) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q25 q27 :); have q34 := (fun (q29 : Oom.Holds true (Oom.dot
     (Int.negSucc 500057) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q33 := (Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q29 :); (q26 q33 :) :); (Oom.pivot _ _ q28 q34 :)
   let q37 := Oom.L (Nat.card I)
   let q38 := Oom.dot (Int.ofNat 1) q37 Oom.dotZ
   let q39 := Oom.dot (Int.negSucc 1000115) Oom.dotU q38
   let q41 := Oom.dot (Int.negSucc 0) q37 Oom.dotZ
   let q42 := Oom.dot (Int.negSucc 6) Oom.dotU q41
   let q43 := Oom.dot (Int.negSucc 1000122) Oom.dotU (Oom.dot (Int.negSucc 0) q37 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))
   have q47 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000123)
   have q48 := Oom.fuse_cancel _ _ _ _ _ _ q47 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.negSucc 6) (Int.negSucc 1000115) (Int.negSucc 0) rfl
   have q51 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q52 := Oom.fuse_left _ _ _ _ _ _ q51 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.negSucc 1000122) (Int.negSucc 1000115) (Int.negSucc 2000238) rfl
   have q60 := fun (q36 : Oom.Miss true (Oom.dot (Int.negSucc 500057) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q39 → False) (q40 : Oom.Miss true q42 → Oom.Miss true q43 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000115) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q44 : Oom.Miss true (Oom.dot (Int.negSucc 500057) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q55 := (Oom.weaken true true
     (Int.negSucc 2000238) (Int.negSucc 500057) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q44 :); have q57 := (Oom.weaken true true (Int.negSucc 1000115) (Int.negSucc 500057) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q44 :);
     have q58 := (fun (q46 : Oom.Holds true q39) => have q50 := (Oom.fuse_pos _ _ _ _ _ _ q49 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q46 :); have q56 := (Oom.fuse_pos _ _ _ _ _ _ q54 rfl rfl rfl true _ q55 q46 :);
     (q40 q50 q56 q57 :) :); (Oom.pivot _ _ (fun (q45 : Oom.Miss true q39) => q36 q44 q45) q58 :)
   let q62 := Oom.dot (Int.negSucc 500057) Oom.dotU q38
   let q63 := Oom.dot (Int.ofNat 1) q37 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
   have q69 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q70 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q71 := Oom.fuse_cancel _ _ _ _ _ _ q70 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.negSucc 1000115) (Int.negSucc 500057) (Int.negSucc 500057) rfl
   have q76 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1500182)
   have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.negSucc 1000123) (Int.negSucc 500057) (Int.negSucc 0) rfl
   have q82 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.negSucc 1000122) (Int.negSucc 500057) (Int.negSucc 1500180) rfl
   have q85 := fun (q61 : Oom.Miss true (Oom.dot (Int.negSucc 1000122) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q62 → Oom.Miss true (Oom.dot (Int.negSucc 1000115) Oom.dotU q63) → False) (q64 : Oom.Miss true
     (Oom.dot (Int.negSucc 1000123) Oom.dotU q41) → Oom.Miss true q43 → Oom.Miss true (Oom.dot (Int.negSucc 1000115) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q39 → False) (q65 : Oom.Miss true (Oom.dot
     (Int.negSucc 500057) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q66 : Oom.Miss true q39) => have q68 := (Oom.weaken true true (Int.negSucc 1000122) (Int.negSucc 500057) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q65 :);
     have q74 := (fun (q67 : Oom.Miss true q62) => have q73 := (Oom.fuse_neg _ _ _ _ _ _ q72 rfl rfl rfl true _ q65 q67 :); (q61 q68 q67 q73 :) :); have q80 := (Oom.weaken true true (Int.negSucc 1000115) (Int.negSucc 500057) (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q65 :); have q81 := (Oom.weaken true true (Int.negSucc 1500180) (Int.negSucc 500057) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q65 :); have q84 := (fun (q75 : Oom.Holds true q62) =>
     have q79 := (Oom.fuse_pos _ _ _ _ _ _ q78 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q75 :); have q83 := (Oom.fuse_pos _ _ _ _ _ _ q82 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q81 q75 :);
     (q64 q79 q83 q80 q66 :) :); (Oom.pivot _ _ q74 q84 :)
   let q87 := Oom.L (1 + Nat.card I)
   let q88 := Oom.dot (Int.ofNat 1) q87 Oom.dotZ
   let q89 := Oom.dot (Int.ofNat 0) Oom.dotU q88
   let q91 := Oom.dot (Int.negSucc 0) q87 Oom.dotZ
   let q92 := Oom.dot (Int.negSucc 0) q87 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
   let q93 := Oom.dot (Int.negSucc 1000122) Oom.dotU q92
   let q94 := Oom.dot (Int.negSucc 0) q87 q38
   let q95 := Oom.dot (Int.negSucc 0) q87 q63
   let q96 := Oom.dot (Int.negSucc 1000115) Oom.dotU q95
   let q97 := Oom.dot (Int.negSucc 0) q87 (Oom.dot (Int.ofNat 2) q37 Oom.dotZ)
   have q103 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000124)
   have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 q87 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.negSucc 1000123) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q107 := Oom.fuse_left _ _ _ _ _ _ q51 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q108 := Oom.fuse_cancel _ _ _ _ _ _ q107 q87 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.negSucc 1000122) (Int.ofNat 0) (Int.negSucc 1000122) rfl
   have q112 := Oom.fuse_left _ _ _ _ _ _ q52 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q113 := Oom.fuse_cancel _ _ _ _ _ _ q112 q87 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.negSucc 1000115) (Int.ofNat 0) (Int.negSucc 1000115) rfl
   have q116 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
   have q117 := Oom.fuse_left _ _ _ _ _ _ q116 q37 (Int.ofNat 2) (Int.ofNat 1) rfl
   have q118 := Oom.fuse_cancel _ _ _ _ _ _ q117 q87 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.negSucc 1000115) (Int.ofNat 0) (Int.negSucc 500057) rfl
   have q124 := fun (q86 : Oom.Miss false q89 → False) (q90 : Oom.Miss true (Oom.dot (Int.negSucc 1000123) Oom.dotU q91) → Oom.Miss true q93 → Oom.Miss true (Oom.dot (Int.negSucc 1000122) Oom.dotU q94) → Oom.Miss true q96 → Oom.Miss true
     (Oom.dot (Int.negSucc 1000115) Oom.dotU q97) → False) (q98 : Oom.Miss true (Oom.dot (Int.negSucc 1000122) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q99 : Oom.Miss true q62) (q100 : Oom.Miss true (Oom.dot
     (Int.negSucc 1000115) Oom.dotU q63)) => have q110 := (Oom.weaken true true (Int.negSucc 1000122) (Int.negSucc 500057) q38 rfl q99 :); have q122 := (fun (q102 : Oom.Holds false q89) =>
     have q106 := (Oom.fuse_pos _ _ _ _ _ _ q105 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q102 :); have q111 := (Oom.fuse_pos _ _ _ _ _ _ q109 rfl rfl rfl true _ q110 q102 :);
     have q115 := (Oom.fuse_pos _ _ _ _ _ _ q114 rfl rfl rfl true _ q100 q102 :); have q120 := (Oom.fuse_pos _ _ _ _ _ _ q119 rfl rfl rfl true _ q99 q102 :); (q90 q106 (@Oom.fuse_pos _ _ _ q93 q89 _ (@Oom.fuse_both _ _ _ q92 q88 _
     (@Oom.fuse_cancel _ _ _ _ _ _ q52 q87 _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q98 q102) q111 q115 q120 :) :); (Oom.pivot _ _ (fun (q101 : Oom.Miss false q89) => q86 q101) q122 :)
   have q125 := Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + Nat.card I))
   have q126 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 q87 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q129 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q131 := Oom.fuse_pos _ _ _ _ _ _ q130 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
   have q132 := Oom.fuse_neg _ _ _ _ _ _ q128 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q131
   have q133 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q87 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ (And.left q125) q132
   let q135 := Oom.L (1 + width (Option (Call n w)))
   let q136 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q135 Oom.dotZ)
   let q138 := Oom.dot (Int.negSucc 0) q135 q91
   let q139 := Oom.dot (Int.negSucc 1000123) Oom.dotU q138
   let q140 := Oom.dot (Int.negSucc 1000122) Oom.dotU (Oom.dot (Int.negSucc 0) q135 q92)
   let q141 := Oom.dot (Int.negSucc 0) q135 q94
   let q142 := Oom.dot (Int.negSucc 1000115) Oom.dotU (Oom.dot (Int.negSucc 0) q135 q95)
   have q150 := Oom.fuse_left _ _ _ _ _ _ q51 q87 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q151 := Oom.fuse_cancel _ _ _ _ _ _ q150 q135 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.negSucc 1000123) (Int.ofNat 0) (Int.negSucc 1000123) rfl
   have q154 := Oom.fuse_left _ _ _ _ _ _ q52 q87 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 q135 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.negSucc 1000122) (Int.ofNat 0) (Int.negSucc 1000122) rfl
   have q158 := Oom.fuse_left _ _ _ _ _ _ q107 q87 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 q135 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.negSucc 1000122) (Int.ofNat 0) (Int.negSucc 1000122) rfl
   have q162 := Oom.fuse_left _ _ _ _ _ _ q112 q87 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q163 := Oom.fuse_cancel _ _ _ _ _ _ q162 q135 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q164 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.negSucc 1000115) (Int.ofNat 0) (Int.negSucc 1000115) rfl
   have q166 := Oom.fuse_left _ _ _ _ _ _ q51 q37 (Int.ofNat 2) (Int.ofNat 2) rfl
   have q167 := Oom.fuse_left _ _ _ _ _ _ q166 q87 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 q135 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.negSucc 1000115) (Int.ofNat 0) (Int.negSucc 1000115) rfl
   have q173 := fun (q134 : Oom.Miss false q136 → False) (q137 : Oom.Miss true q139 → Oom.Miss true q140 → Oom.Miss true (Oom.dot (Int.negSucc 1000122) Oom.dotU q141) → Oom.Miss true q142 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000115) Oom.dotU (Oom.dot (Int.negSucc 0) q135 q97)) → False) (q143 : Oom.Miss true (Oom.dot (Int.negSucc 1000123) Oom.dotU q91)) (q144 : Oom.Miss true q93) (q145 : Oom.Miss true (Oom.dot
     (Int.negSucc 1000122) Oom.dotU q94)) (q146 : Oom.Miss true q96) (q147 : Oom.Miss true (Oom.dot (Int.negSucc 1000115) Oom.dotU q97)) => have q171 := (fun (q149 : Oom.Holds false q136) => have q153 := (Oom.fuse_pos _ _ _ _ _ _ q152
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q143 q149 :); have q157 := (Oom.fuse_pos _ _ _ _ _ _ q156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q144 q149 :);
     have q161 := (Oom.fuse_pos _ _ _ _ _ _ q160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q145 q149 :); have q165 := (Oom.fuse_pos _ _ _ _ _ _ q164 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q146 q149 :); have q170 := (Oom.fuse_pos _ _ _ _ _ _ q169 rfl rfl rfl true _ q147 q149 :); (q137 q153 q157 q161 q165 q170 :) :); (Oom.pivot _ _ (fun (q148 : Oom.Miss false q136) => q134 q148) q171 :)
   have q174 := Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + width (Option (Call n w))))
   have q175 := Oom.fuse_cancel _ _ _ _ _ _ q126 q135 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q176 := Oom.fuse_both _ _ _ _ _ _ q175 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q177 := Oom.fuse_neg _ _ _ _ _ _ q176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q131
   have q178 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q135 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ (And.left q174) q177
   let q180 := Oom.L q10
   let q181 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q180 q38)
   let q183 := Oom.dot (Int.negSucc 1000115) Oom.dotU (Oom.dot (Int.ofNat 1) q180 q141)
   have q191 := Oom.fuse_right _ _ _ _ _ _ q51 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q192 := Oom.fuse_left _ _ _ _ _ _ q191 q87 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q193 := Oom.fuse_left _ _ _ _ _ _ q192 q135 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 q180 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.negSucc 1000122) (Int.ofNat 0) (Int.negSucc 1000122) rfl
   have q197 := Oom.fuse_both _ _ _ _ _ _ q51 q37 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q198 := Oom.fuse_left _ _ _ _ _ _ q197 q87 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q199 := Oom.fuse_left _ _ _ _ _ _ q198 q135 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q200 := Oom.fuse_cancel _ _ _ _ _ _ q199 q180 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q201 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.negSucc 1000115) (Int.ofNat 0) (Int.negSucc 1000115) rfl
   have q205 := fun (q179 : Oom.Miss false q181 → False) (q182 : Oom.Miss true q139 → Oom.Miss true q140 → Oom.Miss true (Oom.dot (Int.negSucc 1000122) Oom.dotU (Oom.dot
     (Int.ofNat 1) q180 q138)) → Oom.Miss true q142 → Oom.Miss true q183 → False) (q184 : Oom.Miss true q139) (q185 : Oom.Miss true q140) (q186 : Oom.Miss true (Oom.dot (Int.negSucc 1000122) Oom.dotU q141)) (q187 : Oom.Miss true q142)
     (q188 : Oom.Miss true (Oom.dot (Int.negSucc 1000115) Oom.dotU (Oom.dot (Int.negSucc 0) q135 q97))) => have q203 := (fun (q190 : Oom.Holds false q181) => have q196 := (Oom.fuse_pos _ _ _ _ _ _ q195 rfl rfl rfl true _ q186 q190 :);
     have q202 := (Oom.fuse_pos _ _ _ _ _ _ q201 rfl rfl rfl true _ q188 q190 :); (q182 q184 q185 q196 q187 q202 :) :); (Oom.pivot _ _ (fun (q189 : Oom.Miss false q181) => q179 q189) q203 :)
   let q207 := 1 + width (Option (Call n w)) + q10
   let q208 := Oom.L q207
   let q209 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q208 (Oom.dot (Int.negSucc 0) q135 Oom.dotZ))
   let q211 := Oom.dot (Int.negSucc 0) q208 q91
   let q212 := Oom.dot (Int.negSucc 0) q208 q92
   let q213 := Oom.dot (Int.negSucc 1000122) Oom.dotU q212
   let q214 := Oom.dot (Int.negSucc 0) q208 (Oom.dot (Int.ofNat 1) q180 q91)
   let q215 := Oom.dot (Int.negSucc 1000122) Oom.dotU q214
   let q216 := Oom.dot (Int.negSucc 1000115) Oom.dotU (Oom.dot (Int.negSucc 0) q208 q95)
   let q217 := Oom.dot (Int.negSucc 1000115) Oom.dotU (Oom.dot (Int.negSucc 0) q208 (Oom.dot (Int.ofNat 1) q180 q94))
   have q225 := Oom.fuse_right _ _ _ _ _ _ q150 q135 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q226 := Oom.fuse_cancel _ _ _ _ _ _ q225 q208 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.negSucc 1000123) (Int.ofNat 0) (Int.negSucc 1000123) (@Eq.refl ℤ (Int.negSucc 1000123))
   have q229 := Oom.fuse_right _ _ _ _ _ _ q154 q135 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 q208 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.negSucc 1000122) (Int.ofNat 0) (Int.negSucc 1000122) (@Eq.refl ℤ (Int.negSucc 1000122))
   have q233 := Oom.fuse_left _ _ _ _ _ _ q225 q180 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q234 := Oom.fuse_cancel _ _ _ _ _ _ q233 q208 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.negSucc 1000122) (Int.ofNat 0) (Int.negSucc 1000122) (@Eq.refl ℤ (Int.negSucc 1000122))
   have q237 := Oom.fuse_right _ _ _ _ _ _ q162 q135 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q238 := Oom.fuse_cancel _ _ _ _ _ _ q237 q208 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q239 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.negSucc 1000115) (Int.ofNat 0) (Int.negSucc 1000115) (@Eq.refl ℤ (Int.negSucc 1000115))
   have q241 := Oom.fuse_right _ _ _ _ _ _ q158 q135 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q242 := Oom.fuse_left _ _ _ _ _ _ q241 q180 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q243 := Oom.fuse_cancel _ _ _ _ _ _ q242 q208 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q244 := Oom.fuse_both _ _ _ _ _ _ q243 Oom.dotU (Int.negSucc 1000115) (Int.ofNat 0) (Int.negSucc 1000115) (@Eq.refl ℤ (Int.negSucc 1000115))
   have q248 := fun (q206 : Oom.Miss false q209 → False) (q210 : Oom.Miss true (Oom.dot (Int.negSucc 1000123) Oom.dotU q211) → Oom.Miss true q213 → Oom.Miss true q215 → Oom.Miss true q216 → Oom.Miss true q217 → False)
     (q218 : Oom.Miss true q139) (q219 : Oom.Miss true q140) (q220 : Oom.Miss true (Oom.dot (Int.negSucc 1000122) Oom.dotU (Oom.dot (Int.ofNat 1) q180 q138))) (q221 : Oom.Miss true q142) (q222 : Oom.Miss true q183) => have q246 := (fun
     (q224 : Oom.Holds false q209) => have q228 := (Oom.fuse_pos _ _ _ _ _ _ q227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q218 q224 :); have q232 := (Oom.fuse_pos _ _ _ _ _ _ q231 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q219 q224 :); have q236 := (Oom.fuse_pos _ _ _ _ _ _ q235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q220 q224 :); have q240 := (Oom.fuse_pos _ _ _ _ _ _ q239
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q221 q224 :); have q245 := (Oom.fuse_pos _ _ _ _ _ _ q244 rfl rfl rfl true _ q222 q224 :); (q210 q228 q232 q236 q240 q245 :) :);
     (Oom.pivot _ _ (fun (q223 : Oom.Miss false q209) => q206 q223) q246 :)
   let q250 := Oom.dot (Int.negSucc 1000126) Oom.dotU q211
   let q251 := Oom.L (Nat.clog 2 k)
   let q252 := Oom.dot (Int.ofNat 1) q251 q211
   let q253 := Oom.dot (Int.negSucc 1000122) Oom.dotU q252
   let q255 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q251 Oom.dotZ)
   let q256 := Oom.dot (Int.ofNat 1) q208 q88
   let q257 := Oom.dot (Int.negSucc 0) q251 q256
   let q258 := Oom.dot (Int.negSucc 0) q251 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
   let q259 := Oom.dot (Int.ofNat 1) q180 Oom.dotZ
   let q260 := Oom.dot (Int.negSucc 0) q251 q259
   let q261 := Oom.dot (Int.negSucc 0) q251 q63
   let q262 := Oom.dot (Int.ofNat 1) q180 q38
   let q263 := Oom.dot (Int.negSucc 0) q251 q262
   have q273 := Oom.fuse_right _ _ _ _ _ _ q51 q87 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q274 := Oom.fuse_right _ _ _ _ _ _ q273 q208 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q275 := Oom.fuse_cancel _ _ _ _ _ _ q274 q251 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.negSucc 0) (Int.negSucc 1000122) (Int.negSucc 1000123) rfl
   have q278 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 54)
   have q279 := Oom.fuse_cancel _ _ _ _ _ _ q278 q87 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q280 := Oom.fuse_cancel _ _ _ _ _ _ q279 q208 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q281 := Oom.fuse_cancel _ _ _ _ _ _ q280 q251 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.ofNat 1000069) (Int.negSucc 1000122) (Int.negSucc 0) rfl
   have q284 := Oom.fuse_right _ _ _ _ _ _ q52 q87 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q285 := Oom.fuse_right _ _ _ _ _ _ q284 q208 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q286 := Oom.fuse_cancel _ _ _ _ _ _ q285 q251 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.negSucc 22) (Int.negSucc 1000122) (Int.negSucc 1000145) rfl
   have q290 := Oom.fuse_left _ _ _ _ _ _ q273 q180 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q291 := Oom.fuse_right _ _ _ _ _ _ q290 q208 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q292 := Oom.fuse_cancel _ _ _ _ _ _ q291 q251 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q293 := Oom.fuse_both _ _ _ _ _ _ q292 Oom.dotU (Int.negSucc 22) (Int.negSucc 1000122) (Int.negSucc 1000145) rfl
   have q296 := Oom.fuse_right _ _ _ _ _ _ q112 q87 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q297 := Oom.fuse_right _ _ _ _ _ _ q296 q208 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q298 := Oom.fuse_cancel _ _ _ _ _ _ q297 q251 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.negSucc 15) (Int.negSucc 1000122) (Int.negSucc 1000138) (@Eq.refl ℤ (Int.negSucc 1000138))
   have q302 := Oom.fuse_right _ _ _ _ _ _ q107 q87 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q303 := Oom.fuse_left _ _ _ _ _ _ q302 q180 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q304 := Oom.fuse_right _ _ _ _ _ _ q303 q208 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q305 := Oom.fuse_cancel _ _ _ _ _ _ q304 q251 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q306 := Oom.fuse_both _ _ _ _ _ _ q305 Oom.dotU (Int.negSucc 15) (Int.negSucc 1000122) (Int.negSucc 1000138) rfl
   have q310 := fun (q249 : Oom.Miss true q250 → Oom.Miss true q213 → Oom.Miss true q253 → Oom.Miss true q215 → Oom.Miss true q216 → Oom.Miss true q217 → False) (q254 : Oom.Miss false q255 → Oom.Miss true (Oom.dot
     (Int.ofNat 1000069) Oom.dotU q257) → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU q258) → Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU q260) → Oom.Miss true (Oom.dot (Int.negSucc 15) Oom.dotU q261) → Oom.Miss true (Oom.dot
     (Int.negSucc 15) Oom.dotU q263) → False) (q264 : Oom.Miss true (Oom.dot (Int.negSucc 1000123) Oom.dotU q211)) (q265 : Oom.Miss true q213) (q266 : Oom.Miss true q215) (q267 : Oom.Miss true q216) (q268 : Oom.Miss true q217) =>
     have q270 := (Oom.weaken true true (Int.negSucc 1000126) (Int.negSucc 1000123) q211 rfl q264 :); have q271 := (fun (q269 : Oom.Miss true q253) => q249 q270 q265 q269 q266 q267 q268 :); have q288 := (Oom.weaken true true
     (Int.negSucc 1000145) (Int.negSucc 1000122) q212 rfl q265 :); have q294 := (Oom.weaken true true (Int.negSucc 1000145) (Int.negSucc 1000122) q214 rfl q266 :); have q300 := (Oom.weaken true true (Int.negSucc 1000138)
     (Int.negSucc 1000115) (Oom.dot (Int.negSucc 0) q208 q95) rfl q267 :); have q307 := (Oom.weaken true true (Int.negSucc 1000138) (Int.negSucc 1000115) (Oom.dot (Int.negSucc 0) q208 (Oom.dot (Int.ofNat 1) q180 q94)) rfl q268 :);
     have q309 := (fun (q272 : Oom.Holds true q253) => have q277 := (Oom.fuse_pos _ _ _ _ _ _ q276 rfl rfl rfl false _ q264 q272 :); have q283 := (Oom.fuse_pos _ _ _ _ _ _ q282 rfl rfl rfl true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q272 :); have q289 := (Oom.fuse_pos _ _ _ _ _ _ q287 rfl rfl rfl true _ q288 q272 :); have q295 := (Oom.fuse_pos _ _ _ _ _ _ q293 rfl rfl rfl true _ q294 q272 :); have q301 := (Oom.fuse_pos _ _ _ _ _ _ q299
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q300 q272 :); have q308 := (Oom.fuse_pos _ _ _ _ _ _ q306 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q307 q272 :);
     (q254 q277 q283 q289 q295 q301 q308 :) :); (Oom.pivot _ _ q271 q309 :)
   let q312 := Oom.L q9
   let q313 := Oom.dot (Int.ofNat 1000100) Oom.dotU (Oom.dot (Int.negSucc 0) q312 q256)
   let q315 := Oom.dot (Int.negSucc 1000130) Oom.dotU (Oom.dot (Int.ofNat 1) q312 q211)
   have q324 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 31)
   have q325 := Oom.fuse_cancel _ _ _ _ _ _ q324 q87 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q326 := Oom.fuse_cancel _ _ _ _ _ _ q325 q208 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 q312 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.negSucc 1000130) (Int.ofNat 1000100) (Int.negSucc 0) rfl
   have q332 := fun (q311 : Oom.Miss false q313 → False) (q314 : Oom.Miss true q315 → Oom.Miss true q250 → Oom.Miss true q213 → Oom.Miss true q253 → Oom.Miss true q215 → Oom.Miss true q216 → Oom.Miss true q217 → False)
     (q316 : Oom.Miss true q250) (q317 : Oom.Miss true q213) (q318 : Oom.Miss true q253) (q319 : Oom.Miss true q215) (q320 : Oom.Miss true q216) (q321 : Oom.Miss true q217) => have q330 := (fun (q323 : Oom.Holds false q313) =>
     have q329 := (Oom.fuse_pos _ _ _ _ _ _ q328 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q323 :); (q314 q329 q316 q317 q318 q319 q320 q321 :) :); (Oom.pivot _ _ (fun (q322 : Oom.Miss false q313) => q311 q322) q330 :)
   have q333 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
   have q334 := Oom.fuse_right _ _ _ _ _ _ q69 q87 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q335 := Oom.fuse_right _ _ _ _ _ _ q334 q208 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q336 := Oom.L q2
   have q337 := Oom.fuse_left _ _ _ _ _ _ q335 q336 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q338 := Oom.fuse_cancel _ _ _ _ _ _ q337 q312 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q339 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000100) (Int.negSucc 1000099) rfl
   have q340 := Oom.fuse_cancel _ _ _ _ _ _ q51 q87 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q341 := Oom.fuse_cancel _ _ _ _ _ _ q340 q208 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q342 := Oom.fuse_cancel _ _ _ _ _ _ q341 q336 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q343 := Oom.fuse_both _ _ _ _ _ _ q342 Oom.dotU (Int.negSucc 1000099) (Int.ofNat 1000100) (Int.ofNat 0) rfl
   let q345 := 2 ^ shield 1000100 * (1 + Nat.card I)
   let q346 := Oom.L (q345 * q207)
   let q347 := Oom.L q345
   let q349 := Oom.dot (Int.negSucc 0) q346 Oom.dotZ
   have q351 := fun (q344 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q346 (Oom.dot (Int.ofNat 1) q208 (Oom.dot (Int.ofNat 1) q347 Oom.dotZ))))) (q348 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU q349)) => And.left (@Oom.Laws.L_mulRow_up q345 q207 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q346 _ _ _ (@Oom.Order.step _ _ q347 q208 _ _ rfl) rfl) q344) q348
   have q352 := Oom.fuse_left _ _ _ _ _ _ q334 q347 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q353 := Oom.fuse_cancel _ _ _ _ _ _ q352 q208 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q354 := Oom.fuse_cancel _ _ _ _ _ _ q353 q346 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q355 := Oom.fuse_both _ _ _ _ _ _ q354 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000100) (Int.negSucc 1000099) (@Eq.refl ℤ (Int.negSucc 1000099))
   let q358 := Oom.dot (Int.negSucc 0) q347 Oom.dotZ
   let q359 := Oom.dot (Int.negSucc 0) Oom.dotU q358
   have q361 := fun (q356 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q347 (Oom.dot (Int.ofNat 1) q87 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1000100)) Oom.dotZ)))) :)) (q357 : Oom.Miss false q359) =>
     And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q345)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q347 _ _ _ (@Oom.Order.step _ _ _ q87 _ _ rfl) rfl) q356) q357
   have q362 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.L (2 ^ shield 1000100) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 q87 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q364 := Oom.fuse_cancel _ _ _ _ _ _ q363 q347 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q365 := Oom.fuse_both _ _ _ _ _ _ q364 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000100) (Int.negSucc 1000099) (@Eq.refl ℤ (Int.negSucc 1000099))
   have q366 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 1000100 :))
   have q367 := And.left (Oom.Laws.V_num _ _ (shield_eq 1000100))
   have q368 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1000100) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000100)) Oom.dotZ)) q367
   have q369 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.V (shield 1000100)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q370 := Oom.fuse_both _ _ _ _ _ _ q369 Oom.dotU (Int.negSucc 1000099) (Int.ofNat 1000100) (Int.ofNat 0) rfl
   have q371 := Oom.fuse_pos _ _ _ _ _ _ q370 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q368
   have q372 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.V (shield 1000100)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q373 := Oom.fuse_cancel _ _ _ _ _ _ q372 (Oom.L (2 ^ shield 1000100) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q374 := Oom.fuse_both _ _ _ _ _ _ q373 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000100) (Int.negSucc 1000099) (@Eq.refl ℤ (Int.negSucc 1000099))
   have q375 := Oom.fuse_neg _ _ _ _ _ _ q374 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q371
   have q376 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000100)) (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000100)) Oom.dotZ))) :) _ q366 q375
   have q377 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.L (2 ^ shield 1000100) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q378 := Oom.fuse_both _ _ _ _ _ _ q377 Oom.dotU (Int.negSucc 1000099) (Int.ofNat 1000100) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q379 := Oom.fuse_pos _ _ _ _ _ _ q378 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q376)
   have q380 := Oom.fuse_neg _ _ _ _ _ _ q365 rfl rfl rfl false false q379
   have q381 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000101)
   have q382 := Oom.fuse_cancel _ _ _ _ _ _ q381 q87 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q383 := Oom.fuse_both _ _ _ _ _ _ q382 Oom.dotU (Int.negSucc 1000100) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q384 := Oom.fuse_pos _ _ _ _ _ _ q383 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q133)
   have q385 := Oom.fuse_cancel _ _ _ _ _ _ q334 q347 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q386 := Oom.fuse_both _ _ _ _ _ _ q385 Oom.dotU (Int.negSucc 0) (Int.ofNat 1000100) (Int.negSucc 1000100) rfl
   have q387 := Oom.fuse_neg _ _ _ _ _ _ q386 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q384
   have q388 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q361 q380 q387)
   have q389 := Oom.fuse_cancel _ _ _ _ _ _ q340 q347 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q390 := Oom.fuse_both _ _ _ _ _ _ q389 Oom.dotU (Int.negSucc 1000099) (Int.ofNat 1000100) (Int.ofNat 0) rfl
   have q391 := Oom.fuse_pos _ _ _ _ _ _ q390 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q388
   have q392 := Oom.fuse_neg _ _ _ _ _ _ q355 rfl rfl rfl false false q391
   have q393 := Oom.fuse_cancel _ _ _ _ _ _ q335 q346 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q394 := Oom.fuse_both _ _ _ _ _ _ q393 Oom.dotU (Int.negSucc 0) (Int.ofNat 1000100) (Int.negSucc 1000100) rfl
   have q395 := Oom.FM.Forward.toHolds _ q209 (And.left (@Oom.Laws.L_add_lo _ q10 q207 rfl))
   have q396 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.negSucc 1000100) (Int.ofNat 0) (Int.negSucc 1000100) rfl
   have q397 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.negSucc 1000100) (Int.ofNat 0) (Int.negSucc 1000100) rfl
   have q398 := Oom.fuse_pos _ _ _ _ _ _ q397 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q384 (Oom.FM.Forward.toHolds _ _ q178)
   have q399 := Oom.fuse_pos _ _ _ _ _ _ q396 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q398 q395
   have q400 := Oom.fuse_neg _ _ _ _ _ _ q394 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q399
   have q401 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q351 q392 q400)
   have q402 := Oom.fuse_cancel _ _ _ _ _ _ q341 q346 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q403 := Oom.fuse_both _ _ _ _ _ _ q402 Oom.dotU (Int.negSucc 1000099) (Int.ofNat 1000100) (Int.ofNat 0) rfl
   have q404 := Oom.fuse_pos _ _ _ _ _ _ q403 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q401
   have q405 := Oom.fuse_left _ _ _ _ _ _ q335 q346 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q406 := Oom.fuse_cancel _ _ _ _ _ _ q405 q336 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q407 := Oom.fuse_both _ _ _ _ _ _ q406 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000100) (Int.negSucc 1000099) (@Eq.refl ℤ (Int.negSucc 1000099))
   have q408 := Oom.fuse_neg _ _ _ _ _ _ q407 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q404
   have q409 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q336 (Oom.dot (Int.ofNat 1) q346 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q2 _ (@Oom.eq_le q2 _ rfl)) q408
   have q410 := Oom.fuse_pos _ _ _ _ _ _ q343 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q409)
   have q411 := Oom.fuse_neg _ _ _ _ _ _ q339 rfl rfl rfl false false q410
   have q412 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
   have q413 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q414 := Oom.L q8
   have q415 := Oom.fuse_cancel _ _ _ _ _ _ q413 q414 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q417 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q419 := Oom.fuse_pos _ _ _ _ _ _ q418 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q420 := Oom.fuse_neg _ _ _ _ _ _ q416 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q419
   let q421 := peak fun (i : I) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
   have q422 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card I * q421))
   have q424 := peak_le (fun (q423 : I) => Nat.le_refl (0 + 0 + 0))
   have q425 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0)))
   have q426 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
   have q427 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q428 := Oom.fuse_pos _ _ _ _ _ _ q427 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q429 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q428
   have q430 := Oom.fuse_cancel _ _ _ _ _ _ q413 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q431 := Oom.fuse_both _ _ _ _ _ _ q430 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q432 := Oom.fuse_neg _ _ _ _ _ _ q431 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q419
   have q433 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q426) q432 q429
   have q434 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q435 := Oom.fuse_both _ _ _ _ _ _ q434 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q436 := Oom.fuse_pos _ _ _ _ _ _ q435 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q433)
   have q437 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) Oom.dotZ))) _ q436
   have q438 := Oom.fuse_cancel _ _ _ _ _ _ q413 (Oom.L (0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q439 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q440 := Oom.fuse_neg _ _ _ _ _ _ q439 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q419
   have q441 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q425) q440 q437
   have q442 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q443 := Oom.fuse_both _ _ _ _ _ _ q442 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q444 := Oom.fuse_pos _ _ _ _ _ _ q443 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q441)
   have q445 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q446 := Oom.fuse_cancel _ _ _ _ _ _ q445 (Oom.L q421) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q447 := Oom.fuse_both _ _ _ _ _ _ q446 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q448 := Oom.fuse_neg _ _ _ _ _ _ q447 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q444
   have q449 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q421) (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + 0)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q424) q448
   have q450 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.L q421) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q451 := Oom.fuse_both _ _ _ _ _ _ q450 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q452 := Oom.fuse_pos _ _ _ _ _ _ q451 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q449)
   let q453 := Oom.L (Nat.card I * q421)
   let q454 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q453 Oom.dotZ)
   have q455 := Oom.FM.Forward.constImp (Oom.Miss false q454) _ q452
   have q456 := Oom.FM.Forward.lift2 (Oom.Miss false q454) _ _ (And.right (And.right q422)) (@Oom.FM.Forward.trivialImp _) q455
   have q457 := Oom.fuse_cancel _ _ _ _ _ _ q51 q453 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q458 := Oom.fuse_both _ _ _ _ _ _ q457 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q459 := Oom.fuse_pos _ _ _ _ _ _ q458 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q456)
   have q460 := Oom.fuse_left _ _ _ _ _ _ q69 q453 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q461 := @Oom.L (@Finset.sum I ℕ _ (@Finset.univ I (Fintype.ofFinite I)) (fun i => 0 + 0 + 0))
   have q462 := Oom.fuse_cancel _ _ _ _ _ _ q460 q461 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q463 := Oom.fuse_both _ _ _ _ _ _ q462 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q464 := Oom.fuse_neg _ _ _ _ _ _ q463 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q459
   have q465 := @Oom.sum_bound I (Fintype.ofFinite I) (fun i => 0 + 0 + 0)
   have q466 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q461 (Oom.dot (Int.ofNat 1) q453 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q465) q464
   have q467 := Oom.fuse_cancel _ _ _ _ _ _ q51 q461 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q468 := Oom.fuse_both _ _ _ _ _ _ q467 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q469 := Oom.fuse_pos _ _ _ _ _ _ q468 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q466)
   have q470 := Oom.fuse_left _ _ _ _ _ _ q69 q461 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q471 := Oom.fuse_cancel _ _ _ _ _ _ q470 (Oom.L q7) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q472 := Oom.fuse_both _ _ _ _ _ _ q471 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q473 := Oom.fuse_neg _ _ _ _ _ _ q472 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q469
   have q474 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q7) (Oom.dot (Int.ofNat 1) q461 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q7 _ (@Oom.eq_le q7 _ rfl)) q473
   have q475 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.L q7) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q476 := Oom.fuse_both _ _ _ _ _ _ q475 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q477 := Oom.fuse_pos _ _ _ _ _ _ q476 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q474)
   have q478 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q414 Oom.dotZ))) _ q477
   have q479 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q414 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q412) q420 q478
   have q480 := Oom.fuse_cancel _ _ _ _ _ _ q51 q414 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q481 := Oom.fuse_both _ _ _ _ _ _ q480 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q482 := Oom.fuse_pos _ _ _ _ _ _ q481 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q479)
   have q483 := Oom.FM.Forward.constImp (Oom.Miss false q313) _ q482
   have q484 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q312 (Oom.dot (Int.ofNat 1) q336 Oom.dotZ)))) _ _ (And.right q333) q411 q483
   let q486 := Oom.L (4096 * Nat.card I)
   let q487 := Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q486 q38)
   have q498 := Oom.fuse_right _ _ _ _ _ _ q52 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q499 := Oom.fuse_left _ _ _ _ _ _ q498 q87 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q500 := Oom.fuse_left _ _ _ _ _ _ q499 q208 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q501 := Oom.fuse_cancel _ _ _ _ _ _ q500 q486 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q502 := Oom.fuse_both _ _ _ _ _ _ q501 Oom.dotU (Int.negSucc 1000127) (Int.ofNat 12) (Int.negSucc 1000115) rfl
   have q504 := Oom.fuse_left _ _ _ _ _ _ q192 q180 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q505 := Oom.fuse_left _ _ _ _ _ _ q504 q208 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q506 := Oom.fuse_cancel _ _ _ _ _ _ q505 q486 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q507 := Oom.fuse_both _ _ _ _ _ _ q506 Oom.dotU (Int.negSucc 1000127) (Int.ofNat 12) (Int.negSucc 1000115) (@Eq.refl ℤ (Int.negSucc 1000115))
   have q511 := fun (q485 : Oom.Miss false q487 → False) (q488 : Oom.Miss true q315 → Oom.Miss true q250 → Oom.Miss true q213 → Oom.Miss true q253 → Oom.Miss true q215 → Oom.Miss true (Oom.dot (Int.negSucc 1000127) Oom.dotU (Oom.dot
     (Int.ofNat 1) q486 q212)) → Oom.Miss true (Oom.dot (Int.negSucc 1000127) Oom.dotU (Oom.dot (Int.ofNat 1) q486 q214)) → False) (q489 : Oom.Miss true q315) (q490 : Oom.Miss true q250) (q491 : Oom.Miss true q213)
     (q492 : Oom.Miss true q253) (q493 : Oom.Miss true q215) (q494 : Oom.Miss true q216) (q495 : Oom.Miss true q217) => have q509 := (fun (q497 : Oom.Holds false q487) =>
     have q503 := (Oom.fuse_pos _ _ _ _ _ _ q502 rfl rfl rfl true _ q494 q497 :); have q508 := (Oom.fuse_pos _ _ _ _ _ _ q507 rfl rfl rfl true _ q495 q497 :); (q488 q489 q490 q491 q492 q493 q503 q508 :) :);
     (Oom.pivot _ _ (fun (q496 : Oom.Miss false q487) => q485 q496) q509 :)
   have q512 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (4096 * Nat.card I))
   have q513 := Oom.fuse_cancel _ _ _ _ _ _ q69 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q514 := Oom.fuse_left _ _ _ _ _ _ q513 (Oom.L 4096) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q515 := Oom.fuse_cancel _ _ _ _ _ _ q514 q486 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q516 := Oom.fuse_both _ _ _ _ _ _ q515 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) (@Eq.refl ℤ (Int.negSucc 11))
   have q517 := Oom.fuse_neg _ _ _ _ _ _ q516 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q51 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4096 rfl 12 (@Eq.refl Bool true))))
   have q518 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 12)
   have q519 := Oom.fuse_cancel _ _ _ _ _ _ q518 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q520 := Oom.fuse_both _ _ _ _ _ _ q519 Oom.dotU (Int.negSucc 12) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q521 := Oom.fuse_pos _ _ _ _ _ _ q520 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
   have q522 := Oom.fuse_right _ _ _ _ _ _ q69 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q523 := Oom.fuse_cancel _ _ _ _ _ _ q522 q486 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q524 := Oom.fuse_both _ _ _ _ _ _ q523 Oom.dotU (Int.negSucc 0) (Int.ofNat 12) (Int.negSucc 12) rfl
   have q525 := Oom.fuse_neg _ _ _ _ _ _ q524 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q521
   have q526 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q486 (Oom.dot (Int.ofNat 1) (Oom.L 4096) q38)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q486 Oom.dotZ))) _ (And.left q512) q517 q525
   let q528 := Oom.L (1 + q10)
   let q529 := Oom.dot (Int.negSucc 1000128) Oom.dotU (Oom.dot (Int.ofNat 1) q528 (Oom.dot (Int.ofNat 1) q486 q211))
   have q541 := Oom.fuse_right _ _ _ _ _ _ q285 q486 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q542 := Oom.fuse_cancel _ _ _ _ _ _ q541 q528 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q543 := Oom.fuse_both _ _ _ _ _ _ q542 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000128) (Int.negSucc 1000127) (@Eq.refl ℤ (Int.negSucc 1000127))
   have q545 := Oom.fuse_right _ _ _ _ _ _ q291 q486 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q546 := Oom.fuse_cancel _ _ _ _ _ _ q545 q528 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q547 := Oom.fuse_both _ _ _ _ _ _ q546 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000128) (Int.negSucc 1000127) (@Eq.refl ℤ (Int.negSucc 1000127))
   have q550 := fun (q527 : Oom.Miss true q315 → Oom.Miss true q250 → Oom.Miss true q213 → Oom.Miss true q253 → Oom.Miss true q215 → Oom.Miss true q529 → False) (q530 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q528 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q528 q259)) → False) (q531 : Oom.Miss true q315) (q532 : Oom.Miss true q250)
     (q533 : Oom.Miss true q213) (q534 : Oom.Miss true q253) (q535 : Oom.Miss true q215) (q536 : Oom.Miss true (Oom.dot (Int.negSucc 1000127) Oom.dotU (Oom.dot (Int.ofNat 1) q486 q212))) (q537 : Oom.Miss true (Oom.dot
     (Int.negSucc 1000127) Oom.dotU (Oom.dot (Int.ofNat 1) q486 q214))) => have q539 := (fun (q538 : Oom.Miss true q529) => q527 q531 q532 q533 q534 q535 q538 :); have q549 := (fun (q540 : Oom.Holds true q529) =>
     have q544 := (Oom.fuse_pos _ _ _ _ _ _ q543 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q536 q540 :); have q548 := (Oom.fuse_pos _ _ _ _ _ _ q547 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q537 q540 :); (q530 q544 q548 :) :); (Oom.pivot _ _ q539 q549 :)
   let q552 := Oom.L q11
   let q553 := Oom.dot (Int.negSucc 1000128) Oom.dotU (Oom.dot (Int.ofNat 1) q552 q211)
   have q564 := Oom.fuse_left _ _ _ _ _ _ q274 q486 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q565 := Oom.fuse_left _ _ _ _ _ _ q564 q528 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q566 := Oom.fuse_cancel _ _ _ _ _ _ q565 q552 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q567 := Oom.fuse_both _ _ _ _ _ _ q566 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000128) (Int.negSucc 1000128) (@Eq.refl ℤ (Int.negSucc 1000128))
   have q570 := Oom.fuse_cancel _ _ _ _ _ _ q274 q552 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q571 := Oom.fuse_both _ _ _ _ _ _ q570 Oom.dotU (Int.negSucc 0) (Int.negSucc 1000128) (Int.negSucc 1000129) rfl
   have q574 := fun (q551 : Oom.Miss true q315 → Oom.Miss true q250 → Oom.Miss true q553 → Oom.Miss true q213 → Oom.Miss true q253 → Oom.Miss true q215 → False) (q554 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q552 (Oom.dot (Int.ofNat 1) q528 (Oom.dot (Int.ofNat 1) q486 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q552 Oom.dotZ)) → False) (q555 : Oom.Miss true q315)
     (q556 : Oom.Miss true q250) (q557 : Oom.Miss true q213) (q558 : Oom.Miss true q253) (q559 : Oom.Miss true q215) (q560 : Oom.Miss true q529) => have q562 := (fun (q561 : Oom.Miss true q553) => q551 q555 q556 q561 q557 q558 q559 :);
     have q569 := (Oom.weaken true true (Int.negSucc 1000129) (Int.negSucc 1000126) q211 rfl q556 :); have q573 := (fun (q563 : Oom.Holds true q553) => have q568 := (Oom.fuse_pos _ _ _ _ _ _ q567 rfl rfl rfl false _ q560 q563 :);
     have q572 := (Oom.fuse_pos _ _ _ _ _ _ q571 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q569 q563 :); (q554 q568 q572 :) :); (Oom.pivot _ _ q562 q573 :)
   let q576 := Oom.L q13
   let q577 := Oom.dot (Int.ofNat 1) q552 Oom.dotZ
   let q578 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q576 q577)
   let q580 := Oom.dot (Int.negSucc 1000128) Oom.dotU (Oom.dot (Int.ofNat 1) q576 q211)
   have q589 := Oom.fuse_left _ _ _ _ _ _ q150 q208 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q590 := Oom.fuse_right _ _ _ _ _ _ q589 q552 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q591 := Oom.fuse_cancel _ _ _ _ _ _ q590 q576 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q592 := Oom.fuse_both _ _ _ _ _ _ q591 Oom.dotU (Int.negSucc 1000128) (Int.ofNat 0) (Int.negSucc 1000128) (@Eq.refl ℤ (Int.negSucc 1000128))
   have q596 := fun (q575 : Oom.Miss false q578 → False) (q579 : Oom.Miss true q315 → Oom.Miss true q250 → Oom.Miss true q580 → Oom.Miss true q213 → Oom.Miss true q253 → Oom.Miss true q215 → False) (q581 : Oom.Miss true q315)
     (q582 : Oom.Miss true q250) (q583 : Oom.Miss true q553) (q584 : Oom.Miss true q213) (q585 : Oom.Miss true q253) (q586 : Oom.Miss true q215) => have q594 := (fun (q588 : Oom.Holds false q578) =>
     have q593 := (Oom.fuse_pos _ _ _ _ _ _ q592 rfl rfl rfl true _ q583 q588 :); (q579 q581 q582 q593 q584 q585 q586 :) :); (Oom.pivot _ _ (fun (q587 : Oom.Miss false q578) => q575 q587) q594 :)
   have q597 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q13))
   have q598 := Oom.fuse_right _ _ _ _ _ _ q69 q552 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q599 := Oom.L q12
   have q600 := Oom.fuse_left _ _ _ _ _ _ q598 q599 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q601 := Oom.fuse_cancel _ _ _ _ _ _ q600 q576 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q602 := Oom.fuse_both _ _ _ _ _ _ q601 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q603 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q12))
   have q604 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q599 q577))) _ _ (And.right q603) (@Oom.FM.Forward.trivialImp _) (@Oom.FM.Forward.constImp _ _ q477)
   have q605 := Oom.fuse_cancel _ _ _ _ _ _ q51 q552 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q606 := Oom.fuse_cancel _ _ _ _ _ _ q605 q599 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q607 := Oom.fuse_both _ _ _ _ _ _ q606 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q608 := Oom.fuse_pos _ _ _ _ _ _ q607 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q604)
   have q609 := Oom.fuse_neg _ _ _ _ _ _ q602 rfl rfl rfl false false q608
   have q610 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q576 (Oom.dot (Int.ofNat 1) q599 Oom.dotZ)))) _ _ (And.left q597) q609 (@Oom.FM.Forward.constImp _ _ q428)
   let q613 := Oom.dot (Int.negSucc 1000127) Oom.dotU q212
   let q614 := Oom.dot (Int.negSucc 1000126) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q252)
   let q615 := Oom.dot (Int.negSucc 1000126) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q212)
   have q626 := Oom.fuse_left _ _ _ _ _ _ q589 q251 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q627 := Oom.fuse_cancel _ _ _ _ _ _ q626 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q628 := Oom.fuse_both _ _ _ _ _ _ q627 Oom.dotU (Int.negSucc 1000126) (Int.ofNat 4) (Int.negSucc 1000122) rfl
   have q630 := Oom.fuse_left _ _ _ _ _ _ q154 q208 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q631 := Oom.fuse_cancel _ _ _ _ _ _ q630 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q632 := Oom.fuse_both _ _ _ _ _ _ q631 Oom.dotU (Int.negSucc 1000126) (Int.ofNat 4) (Int.negSucc 1000122) rfl
   have q634 := Oom.fuse_left _ _ _ _ _ _ q150 q180 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q635 := Oom.fuse_left _ _ _ _ _ _ q634 q208 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q636 := Oom.fuse_cancel _ _ _ _ _ _ q635 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q637 := Oom.fuse_both _ _ _ _ _ _ q636 Oom.dotU (Int.negSucc 1000126) (Int.ofNat 4) (Int.negSucc 1000122) rfl
   have q640 := fun (q611 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ)) → False)
     (q612 : Oom.Miss true q315 → Oom.Miss true q250 → Oom.Miss true q580 → Oom.Miss true q613 → Oom.Miss true q614 → Oom.Miss true q615 → Oom.Miss true (Oom.dot (Int.negSucc 1000126) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 16) q214)) → False) (q616 : Oom.Miss true q315) (q617 : Oom.Miss true q250) (q618 : Oom.Miss true q580) (q619 : Oom.Miss true q213) (q620 : Oom.Miss true q253) (q621 : Oom.Miss true q215) => have q623 := (fun
     (q622 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => q611 q622 :); have q625 := (Oom.weaken true true (Int.negSucc 1000127) (Int.negSucc 1000122) q212 rfl q619 :); have q639 := (fun
     (q624 : Oom.Holds false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => have q629 := (Oom.fuse_pos _ _ _ _ _ _ q628 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q620 q624 :);
     have q633 := (Oom.fuse_pos _ _ _ _ _ _ q632 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q619 q624 :); have q638 := (Oom.fuse_pos _ _ _ _ _ _ q637 rfl rfl rfl true _ q621 q624 :);
     (q612 q616 q617 q618 q625 q629 q633 q638 :) :); (Oom.pivot _ _ q623 q639 :)
   have q641 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 16) 4 (@Eq.refl Bool true)
   let q643 := peak fun (s : SignType × (I → Option (Call n w))) => pop fun (i : I) => Option.isSome (s.2 i) = true
   let q644 := Nat.clog 2 q643
   let q645 := max q644 (Nat.clog 2 1)
   let q646 := Oom.L q645
   let q647 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q646 q259)
   let q649 := Oom.dot (Int.ofNat 1) (Oom.L 16) q211
   have q659 := Oom.fuse_right _ _ _ _ _ _ q150 q180 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q660 := Oom.fuse_left _ _ _ _ _ _ q659 q208 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q661 := Oom.fuse_left _ _ _ _ _ _ q660 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q662 := Oom.fuse_cancel _ _ _ _ _ _ q661 q646 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q663 := Oom.fuse_both _ _ _ _ _ _ q662 Oom.dotU (Int.negSucc 1000126) (Int.ofNat 0) (Int.negSucc 1000126) rfl
   have q667 := fun (q642 : Oom.Miss false q647 → False) (q648 : Oom.Miss true q315 → Oom.Miss true q250 → Oom.Miss true q580 → Oom.Miss true q613 → Oom.Miss true q614 → Oom.Miss true q615 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000126) Oom.dotU (Oom.dot (Int.ofNat 1) q646 q649)) → False) (q650 : Oom.Miss true q315) (q651 : Oom.Miss true q250) (q652 : Oom.Miss true q580) (q653 : Oom.Miss true q613) (q654 : Oom.Miss true q614)
     (q655 : Oom.Miss true q615) (q656 : Oom.Miss true (Oom.dot (Int.negSucc 1000126) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q214))) => have q665 := (fun (q658 : Oom.Holds false q647) =>
     have q664 := (Oom.fuse_pos _ _ _ _ _ _ q663 rfl rfl rfl true _ q656 q658 :); (q648 q650 q651 q652 q653 q654 q655 q664 :) :); (Oom.pivot _ _ (fun (q657 : Oom.Miss false q647) => q642 q657) q665 :)
   have q668 := Oom.fuse_right _ _ _ _ _ _ q69 q180 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q669 := Oom.L q644
   have q670 := Oom.fuse_left _ _ _ _ _ _ q668 q669 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q671 := Oom.fuse_cancel _ _ _ _ _ _ q670 q646 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q672 := Oom.fuse_both _ _ _ _ _ _ q671 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q675 := fun (q673 : SignType × (I → Option (Call n w))) => have q674 := (@pop_le _ q6 (fun i => Option.isSome (q673.2 i) = true) :); (Nat.le_trans q674 (Nat.le_refl (Nat.card I)) :)
   have q676 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q675))
   have q677 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q669 q259)) q676
   have q678 := Oom.fuse_cancel _ _ _ _ _ _ q51 q180 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q679 := Oom.fuse_cancel _ _ _ _ _ _ q678 q669 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q680 := Oom.fuse_both _ _ _ _ _ _ q679 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q681 := Oom.fuse_pos _ _ _ _ _ _ q680 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q677
   have q682 := Oom.fuse_neg _ _ _ _ _ _ q672 rfl rfl rfl false false q681
   have q683 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
   have q684 := Oom.fuse_cancel _ _ _ _ _ _ q413 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q685 := Oom.fuse_both _ _ _ _ _ _ q684 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q686 := Oom.fuse_neg _ _ _ _ _ _ q685 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q419
   have q687 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q683)) q686
   have q688 := Oom.fuse_left _ _ _ _ _ _ q51 q180 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q689 := Oom.fuse_cancel _ _ _ _ _ _ q688 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q690 := Oom.fuse_both _ _ _ _ _ _ q689 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q691 := Oom.fuse_both _ _ _ _ _ _ q678 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q692 := Oom.fuse_pos _ _ _ _ _ _ q691 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base q10))
   have q693 := Oom.fuse_pos _ _ _ _ _ _ q690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q692 (Oom.FM.Forward.toHolds _ _ q687)
   have q694 := Oom.fuse_left _ _ _ _ _ _ q668 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q695 := Oom.fuse_cancel _ _ _ _ _ _ q694 q646 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q696 := Oom.fuse_both _ _ _ _ _ _ q695 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q697 := Oom.fuse_neg _ _ _ _ _ _ q696 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q693
   have q698 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q646 (Oom.dot (Int.ofNat 1) q669 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q646
     (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q645)) q682 q697
   let q700 := Oom.L (q645 + 1)
   let q701 := Oom.dot (Int.negSucc 1000127) Oom.dotU (Oom.dot (Int.ofNat 1) q700 q649)
   have q713 := Oom.fuse_right _ _ _ _ _ _ q274 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q714 := Oom.fuse_left _ _ _ _ _ _ q713 q646 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q715 := Oom.fuse_cancel _ _ _ _ _ _ q714 q700 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q716 := Oom.fuse_both _ _ _ _ _ _ q715 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000127) (Int.negSucc 1000126) (@Eq.refl ℤ (Int.negSucc 1000126))
   have q718 := Oom.fuse_right _ _ _ _ _ _ q285 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q719 := Oom.fuse_cancel _ _ _ _ _ _ q718 q700 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q720 := Oom.fuse_both _ _ _ _ _ _ q719 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000127) (Int.negSucc 1000126) (@Eq.refl ℤ (Int.negSucc 1000126))
   have q723 := fun (q699 : Oom.Miss true q315 → Oom.Miss true q250 → Oom.Miss true q580 → Oom.Miss true q613 → Oom.Miss true q701 → Oom.Miss true q614 → Oom.Miss true q615 → False) (q702 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) q700 (Oom.dot (Int.ofNat 1) q646 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q700 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q703 : Oom.Miss true q315)
     (q704 : Oom.Miss true q250) (q705 : Oom.Miss true q580) (q706 : Oom.Miss true q613) (q707 : Oom.Miss true q614) (q708 : Oom.Miss true q615) (q709 : Oom.Miss true (Oom.dot (Int.negSucc 1000126) Oom.dotU (Oom.dot
     (Int.ofNat 1) q646 q649))) => have q711 := (fun (q710 : Oom.Miss true q701) => q699 q703 q704 q705 q706 q710 q707 q708 :); have q722 := (fun (q712 : Oom.Holds true q701) =>
     have q717 := (Oom.fuse_pos _ _ _ _ _ _ q716 rfl rfl rfl false _ q709 q712 :); have q721 := (Oom.fuse_pos _ _ _ _ _ _ q720 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q708 q712 :); (q702 q717 q721 :) :);
     (Oom.pivot _ _ q711 q722 :)
   let q725 := Oom.L q14
   let q726 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q725 (Oom.dot (Int.ofNat 1) q700 Oom.dotZ))
   let q728 := Oom.dot (Int.negSucc 1000127) Oom.dotU (Oom.dot (Int.ofNat 1) q725 q649)
   have q738 := Oom.fuse_left _ _ _ _ _ _ q589 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q739 := Oom.fuse_right _ _ _ _ _ _ q738 q700 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q740 := Oom.fuse_cancel _ _ _ _ _ _ q739 q725 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q741 := Oom.fuse_both _ _ _ _ _ _ q740 Oom.dotU (Int.negSucc 1000127) (Int.ofNat 0) (Int.negSucc 1000127) (@Eq.refl ℤ (Int.negSucc 1000127))
   have q745 := fun (q724 : Oom.Miss false q726 → False) (q727 : Oom.Miss true q315 → Oom.Miss true q250 → Oom.Miss true q580 → Oom.Miss true q613 → Oom.Miss true q728 → Oom.Miss true q614 → Oom.Miss true q615 → False)
     (q729 : Oom.Miss true q315) (q730 : Oom.Miss true q250) (q731 : Oom.Miss true q580) (q732 : Oom.Miss true q613) (q733 : Oom.Miss true q701) (q734 : Oom.Miss true q614) (q735 : Oom.Miss true q615) => have q743 := (fun
     (q737 : Oom.Holds false q726) => have q742 := (Oom.fuse_pos _ _ _ _ _ _ q741 rfl rfl rfl true _ q733 q737 :); (q727 q729 q730 q731 q732 q742 q734 q735 :) :); (Oom.pivot _ _ (fun (q736 : Oom.Miss false q726) => q724 q736) q743 :)
   have q746 := Oom.fuse_right _ _ _ _ _ _ q69 q700 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q747 := Oom.fuse_left _ _ _ _ _ _ q746 (Oom.L (Nat.clog 2 (q643 + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q748 := Oom.fuse_cancel _ _ _ _ _ _ q747 q725 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q749 := Oom.fuse_both _ _ _ _ _ _ q748 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q750 := Oom.fuse_cancel _ _ _ _ _ _ q51 q700 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q751 := Oom.fuse_cancel _ _ _ _ _ _ q750 (Oom.L (Nat.clog 2 (q643 + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q752 := Oom.fuse_both _ _ _ _ _ _ q751 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q753 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (q643 + 1))) (Oom.dot (Int.ofNat 1) q700 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.add q643 _))
   have q754 := Oom.fuse_pos _ _ _ _ _ _ q752 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q753
   have q755 := Oom.fuse_neg _ _ _ _ _ _ q749 rfl rfl rfl false false q754
   have q756 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q725 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (q643 + 1))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow q14 _ (@Oom.eq_le q14 _ rfl)) q755
   let q758 := Nat.clog (OfNat.ofNat (nat_lit 2)) (peak fun (s : SignType × (I → Option (Call n w))) => k)
   let q759 := max q758 (Nat.clog 2 1)
   let q760 := Oom.L q759
   let q761 := Oom.dot (Int.ofNat 1) q251 Oom.dotZ
   let q762 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q760 q761)
   have q773 := Oom.fuse_right _ _ _ _ _ _ q589 q251 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q774 := Oom.fuse_left _ _ _ _ _ _ q773 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q775 := Oom.fuse_cancel _ _ _ _ _ _ q774 q760 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q776 := Oom.fuse_both _ _ _ _ _ _ q775 Oom.dotU (Int.negSucc 1000126) (Int.ofNat 0) (Int.negSucc 1000126) (@Eq.refl ℤ (Int.negSucc 1000126))
   have q780 := fun (q757 : Oom.Miss false q762 → False) (q763 : Oom.Miss true q315 → Oom.Miss true q250 → Oom.Miss true q580 → Oom.Miss true q613 → Oom.Miss true q728 → Oom.Miss true (Oom.dot (Int.negSucc 1000126) Oom.dotU (Oom.dot
     (Int.ofNat 1) q760 q649)) → Oom.Miss true q615 → False) (q764 : Oom.Miss true q315) (q765 : Oom.Miss true q250) (q766 : Oom.Miss true q580) (q767 : Oom.Miss true q613) (q768 : Oom.Miss true q728) (q769 : Oom.Miss true q614)
     (q770 : Oom.Miss true q615) => have q778 := (fun (q772 : Oom.Holds false q762) => have q777 := (Oom.fuse_pos _ _ _ _ _ _ q776 rfl rfl rfl true _ q769 q772 :); (q763 q764 q765 q766 q767 q768 q777 q770 :) :);
     (Oom.pivot _ _ (fun (q771 : Oom.Miss false q762) => q757 q771) q778 :)
   have q781 := Oom.fuse_right _ _ _ _ _ _ q69 q251 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q782 := Oom.fuse_left _ _ _ _ _ _ q781 (Oom.L q758) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q783 := Oom.fuse_cancel _ _ _ _ _ _ q782 q760 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q784 := Oom.fuse_both _ _ _ _ _ _ q783 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q786 := fun (q785 : SignType × (I → Option (Call n w))) => Nat.le_refl k
   have q787 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (peak_le q786))
   have q788 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q758) q761)) q787
   have q789 := Oom.fuse_cancel _ _ _ _ _ _ q51 q251 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q790 := Oom.fuse_cancel _ _ _ _ _ _ q789 (Oom.L q758) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q791 := Oom.fuse_both _ _ _ _ _ _ q790 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q792 := Oom.fuse_pos _ _ _ _ _ _ q791 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q788
   have q793 := Oom.fuse_neg _ _ _ _ _ _ q784 rfl rfl rfl false false q792
   have q794 := Oom.fuse_left _ _ _ _ _ _ q51 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q795 := Oom.fuse_cancel _ _ _ _ _ _ q794 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q796 := Oom.fuse_both _ _ _ _ _ _ q795 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q797 := Oom.fuse_both _ _ _ _ _ _ q789 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q798 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base (Nat.clog 2 k))
   have q799 := Oom.fuse_pos _ _ _ _ _ _ q797 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q798
   have q800 := Oom.fuse_pos _ _ _ _ _ _ q796 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q799 (Oom.FM.Forward.toHolds _ _ q687)
   have q801 := Oom.fuse_left _ _ _ _ _ _ q781 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q802 := Oom.fuse_cancel _ _ _ _ _ _ q801 q760 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q803 := Oom.fuse_both _ _ _ _ _ _ q802 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q804 := Oom.fuse_neg _ _ _ _ _ _ q803 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q800
   have q805 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q760 (Oom.dot (Int.ofNat 1) (Oom.L q758) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q760 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q759)) q793 q804
   let q807 := Oom.L (q759 + 1)
   let q808 := Oom.dot (Int.negSucc 1000127) Oom.dotU (Oom.dot (Int.ofNat 1) q807 q649)
   have q820 := Oom.fuse_left _ _ _ _ _ _ q713 q760 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q821 := Oom.fuse_cancel _ _ _ _ _ _ q820 q807 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q822 := Oom.fuse_both _ _ _ _ _ _ q821 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000127) (Int.negSucc 1000126) (@Eq.refl ℤ (Int.negSucc 1000126))
   have q826 := fun (q806 : Oom.Miss true q315 → Oom.Miss true q250 → Oom.Miss true q580 → Oom.Miss true q613 → Oom.Miss true q728 → Oom.Miss true q808 → False) (q809 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q807 (Oom.dot (Int.ofNat 1) q760 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q807 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q810 : Oom.Miss true q315)
     (q811 : Oom.Miss true q250) (q812 : Oom.Miss true q580) (q813 : Oom.Miss true q613) (q814 : Oom.Miss true q728) (q815 : Oom.Miss true (Oom.dot (Int.negSucc 1000126) Oom.dotU (Oom.dot (Int.ofNat 1) q760 q649)))
     (q816 : Oom.Miss true q615) => have q818 := (fun (q817 : Oom.Miss true q808) => q806 q810 q811 q812 q813 q814 q817 :); have q825 := (fun (q819 : Oom.Holds true q808) => have q823 := (Oom.fuse_pos _ _ _ _ _ _ q822 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q815 q819 :); (q809 q823 (@Oom.fuse_pos _ _ _ _ q808 q615 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q649 _ q718 q807 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.negSucc 1000126))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q816 q819) :) :); (Oom.pivot _ _ q818 q825 :)
   let q828 := Oom.L (span fun (s : SignType × (I → Option (Call n w))) => k)
   let q829 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q828 (Oom.dot (Int.ofNat 1) q807 Oom.dotZ))
   have q839 := Oom.fuse_right _ _ _ _ _ _ q738 q807 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q840 := Oom.fuse_cancel _ _ _ _ _ _ q839 q828 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q841 := Oom.fuse_both _ _ _ _ _ _ q840 Oom.dotU (Int.negSucc 1000127) (Int.ofNat 0) (Int.negSucc 1000127) (@Eq.refl ℤ (Int.negSucc 1000127))
   have q845 := fun (q827 : Oom.Miss false q829 → False) (q830 : Oom.Miss true q315 → Oom.Miss true q250 → Oom.Miss true q580 → Oom.Miss true q613 → Oom.Miss true q728 → Oom.Miss true (Oom.dot (Int.negSucc 1000127) Oom.dotU (Oom.dot
     (Int.ofNat 1) q828 q649)) → False) (q831 : Oom.Miss true q315) (q832 : Oom.Miss true q250) (q833 : Oom.Miss true q580) (q834 : Oom.Miss true q613) (q835 : Oom.Miss true q728) (q836 : Oom.Miss true q808) => have q843 := (fun
     (q838 : Oom.Holds false q829) => have q842 := (Oom.fuse_pos _ _ _ _ _ _ q841 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q836 q838 :); (q830 q831 q832 q833 q834 q835 q842 :) :);
     (Oom.pivot _ _ (fun (q837 : Oom.Miss false q829) => q827 q837) q843 :)
   have q846 := Oom.fuse_right _ _ _ _ _ _ q69 q807 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q847 := Oom.fuse_left _ _ _ _ _ _ q846 (Oom.L (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : SignType × (I → Option (Call n w))) => k) + OfNat.ofNat (nat_lit 1)))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q848 := Oom.fuse_cancel _ _ _ _ _ _ q847 q828 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q849 := Oom.fuse_both _ _ _ _ _ _ q848 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q850 := Oom.fuse_cancel _ _ _ _ _ _ q51 q807 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q851 := Oom.fuse_cancel _ _ _ _ _ _ q850 (Oom.L (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : SignType × (I → Option (Call n w))) => k) + OfNat.ofNat (nat_lit 1)))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q852 := Oom.fuse_both _ _ _ _ _ _ q851 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q853 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : SignType × (I → Option (Call n w))) => k) + OfNat.ofNat
     (nat_lit 1)))) (Oom.dot (Int.ofNat (nat_lit 1)) q807 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _))
   have q854 := Oom.fuse_pos _ _ _ _ _ _ q852 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q853
   have q855 := Oom.fuse_neg _ _ _ _ _ _ q849 rfl rfl rfl false false q854
   have q856 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q828 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun
     (s : SignType × (I → Option (Call n w))) => k) + OfNat.ofNat (nat_lit 1)))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q855
   let q858 := Oom.L q15
   let q859 := Oom.dot (Int.negSucc 1000127) Oom.dotU (Oom.dot (Int.ofNat 1) q858 q649)
   have q870 := Oom.fuse_left _ _ _ _ _ _ q713 q725 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q871 := Oom.fuse_cancel _ _ _ _ _ _ q870 q858 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q872 := Oom.fuse_both _ _ _ _ _ _ q871 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000127) (Int.negSucc 1000127) (@Eq.refl ℤ (Int.negSucc 1000127))
   have q874 := Oom.fuse_left _ _ _ _ _ _ q713 q828 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q875 := Oom.fuse_cancel _ _ _ _ _ _ q874 q858 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q876 := Oom.fuse_both _ _ _ _ _ _ q875 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000127) (Int.negSucc 1000127) (@Eq.refl ℤ (Int.negSucc 1000127))
   have q879 := fun (q857 : Oom.Miss true q315 → Oom.Miss true q250 → Oom.Miss true q580 → Oom.Miss true q613 → Oom.Miss true q859 → False) (q860 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q858 (Oom.dot
     (Int.ofNat 1) q725 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q858 (Oom.dot (Int.ofNat 1) q828 Oom.dotZ))) → False) (q861 : Oom.Miss true q315) (q862 : Oom.Miss true q250)
     (q863 : Oom.Miss true q580) (q864 : Oom.Miss true q613) (q865 : Oom.Miss true q728) (q866 : Oom.Miss true (Oom.dot (Int.negSucc 1000127) Oom.dotU (Oom.dot (Int.ofNat 1) q828 q649))) => have q868 := (fun (q867 : Oom.Miss true q859) =>
     q857 q861 q862 q863 q864 q867 :); have q878 := (fun (q869 : Oom.Holds true q859) => have q873 := (Oom.fuse_pos _ _ _ _ _ _ q872 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q865 q869 :);
     have q877 := (Oom.fuse_pos _ _ _ _ _ _ q876 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q866 q869 :); (q860 q873 q877 :) :); (Oom.pivot _ _ q868 q878 :)
   let q881 := Oom.L q16
   let q882 := Oom.dot (Int.negSucc 1000127) Oom.dotU (Oom.dot (Int.ofNat 1) q881 q211)
   have q892 := Oom.fuse_left _ _ _ _ _ _ q274 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q893 := Oom.fuse_left _ _ _ _ _ _ q892 q858 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q894 := Oom.fuse_cancel _ _ _ _ _ _ q893 q881 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q895 := Oom.fuse_both _ _ _ _ _ _ q894 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000127) (Int.negSucc 1000127) (@Eq.refl ℤ (Int.negSucc 1000127))
   have q898 := Oom.fuse_cancel _ _ _ _ _ _ q274 q881 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q899 := Oom.fuse_both _ _ _ _ _ _ q898 Oom.dotU (Int.negSucc 0) (Int.negSucc 1000127) (Int.negSucc 1000128) rfl
   have q902 := fun (q880 : Oom.Miss true q315 → Oom.Miss true q250 → Oom.Miss true q580 → Oom.Miss true q882 → Oom.Miss true q613 → False) (q883 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q881 (Oom.dot
     (Int.ofNat 1) q858 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q881 Oom.dotZ)) → False) (q884 : Oom.Miss true q315) (q885 : Oom.Miss true q250)
     (q886 : Oom.Miss true q580) (q887 : Oom.Miss true q613) (q888 : Oom.Miss true q859) => have q890 := (fun (q889 : Oom.Miss true q882) => q880 q884 q885 q886 q889 q887 :); have q897 := (Oom.weaken true true (Int.negSucc 1000128)
     (Int.negSucc 1000126) q211 rfl q885 :); have q901 := (fun (q891 : Oom.Holds true q882) => have q896 := (Oom.fuse_pos _ _ _ _ _ _ q895 rfl rfl rfl false _ q888 q891 :); have q900 := (Oom.fuse_pos _ _ _ _ _ _ q899 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q897 q891 :); (q883 q896 q900 :) :); (Oom.pivot _ _ q890 q901 :)
   let q904 := Oom.L q17
   let q905 := Oom.dot (Int.negSucc 1000128) Oom.dotU (Oom.dot (Int.ofNat 1) q904 q211)
   have q915 := Oom.fuse_left _ _ _ _ _ _ q274 q881 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q916 := Oom.fuse_cancel _ _ _ _ _ _ q915 q904 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q917 := Oom.fuse_both _ _ _ _ _ _ q916 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000128) (Int.negSucc 1000127) (@Eq.refl ℤ (Int.negSucc 1000127))
   have q921 := fun (q903 : Oom.Miss true q315 → Oom.Miss true q250 → Oom.Miss true q580 → Oom.Miss true q905 → False) (q906 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q904 (Oom.dot
     (Int.ofNat 1) q881 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q904 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q907 : Oom.Miss true q315) (q908 : Oom.Miss true q250)
     (q909 : Oom.Miss true q580) (q910 : Oom.Miss true q882) (q911 : Oom.Miss true q613) => have q913 := (fun (q912 : Oom.Miss true q905) => q903 q907 q908 q909 q912 :); have q920 := (fun (q914 : Oom.Holds true q905) =>
     have q918 := (Oom.fuse_pos _ _ _ _ _ _ q917 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q910 q914 :); (q906 q918 (@Oom.fuse_pos _ _ _ _ q905 q613 (@Oom.fuse_both _ _ _ _ _ q212
     (@Oom.fuse_cancel _ _ _ _ q211 q212 q285 q904 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1000127))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q911 q914) :) :); (Oom.pivot _ _ q913 q920 :)
   let q923 := Oom.L q18
   let q924 := Oom.dot (Int.negSucc 1000129) Oom.dotU (Oom.dot (Int.ofNat 1) q923 q211)
   have q933 := Oom.fuse_left _ _ _ _ _ _ q274 q576 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q934 := Oom.fuse_cancel _ _ _ _ _ _ q933 q923 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q935 := Oom.fuse_both _ _ _ _ _ _ q934 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000129) (Int.negSucc 1000128) (@Eq.refl ℤ (Int.negSucc 1000128))
   have q937 := Oom.fuse_left _ _ _ _ _ _ q274 q904 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q938 := Oom.fuse_cancel _ _ _ _ _ _ q937 q923 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q939 := Oom.fuse_both _ _ _ _ _ _ q938 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000129) (Int.negSucc 1000128) (@Eq.refl ℤ (Int.negSucc 1000128))
   have q942 := fun (q922 : Oom.Miss true q315 → Oom.Miss true q924 → Oom.Miss true q250 → False) (q925 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q923 (Oom.dot (Int.ofNat 1) q576 Oom.dotZ))) → Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q923 (Oom.dot (Int.ofNat 1) q904 Oom.dotZ))) → False) (q926 : Oom.Miss true q315) (q927 : Oom.Miss true q250) (q928 : Oom.Miss true q580) (q929 : Oom.Miss true q905) =>
     have q931 := (fun (q930 : Oom.Miss true q924) => q922 q926 q930 q927 :); have q941 := (fun (q932 : Oom.Holds true q924) => have q936 := (Oom.fuse_pos _ _ _ _ _ _ q935 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q928 q932 :); have q940 := (Oom.fuse_pos _ _ _ _ _ _ q939 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q929 q932 :); (q925 q936 q940 :) :); (Oom.pivot _ _ q931 q941 :)
   let q944 := Oom.L q19
   let q945 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q944 (Oom.dot (Int.ofNat 1) q923 Oom.dotZ))
   let q947 := Oom.dot (Int.negSucc 1000129) Oom.dotU (Oom.dot (Int.ofNat 1) q944 q211)
   have q953 := Oom.fuse_right _ _ _ _ _ _ q589 q923 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q954 := Oom.fuse_cancel _ _ _ _ _ _ q953 q944 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q955 := Oom.fuse_both _ _ _ _ _ _ q954 Oom.dotU (Int.negSucc 1000129) (Int.ofNat 0) (Int.negSucc 1000129) (@Eq.refl ℤ (Int.negSucc 1000129))
   have q959 := fun (q943 : Oom.Miss false q945 → False) (q946 : Oom.Miss true q315 → Oom.Miss true q947 → Oom.Miss true q250 → False) (q948 : Oom.Miss true q315) (q949 : Oom.Miss true q924) (q950 : Oom.Miss true q250) => have q957 := (fun
     (q952 : Oom.Holds false q945) => have q956 := (Oom.fuse_pos _ _ _ _ _ _ q955 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q949 q952 :); (q946 q948 q956 q950 :) :);
     (Oom.pivot _ _ (fun (q951 : Oom.Miss false q945) => q943 q951) q957 :)
   have q960 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q19))
   have q961 := Oom.FM.Forward.lift2 (Oom.Miss false q945) _ _ (And.left q960) (@Oom.FM.Forward.trivialImp _) (@Oom.FM.Forward.constImp _ _ q436)
   have q972 := fun (q962 : Oom.Miss false (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (4 * width SignType)) Oom.dotZ)) → False) (q963 : Oom.Miss true q315 → Oom.Miss true q947 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000129) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (4 * width SignType)) q211)) → False) (q964 : Oom.Miss true q315) (q965 : Oom.Miss true q947) (q966 : Oom.Miss true q250) => have q968 := (fun (q967 : Oom.Miss false (Oom.dot
     (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (4 * width SignType)) Oom.dotZ))) => q962 q967 :); have q971 := (fun (q969 : Oom.Holds false (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (4 * width SignType)) Oom.dotZ))) => q963 q964 q965 (@Oom.fuse_pos _ _ _ _ _ q250 (@Oom.fuse_both _ _ _ _ _ q211 (@Oom.fuse_cancel _ _ _ q211 _ q211 q589 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 1000126)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q966 q969) :); (Oom.pivot _ _ q968 q971 :)
   have q975 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (4 * width SignType))
   have q977 := fun (q973 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (4 * width SignType)) (Oom.dot (Int.ofNat 1) (Oom.L (width SignType)) (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ)))))
     (q974 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (4 * width SignType)) Oom.dotZ))) => And.left q975 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ _ _ _ _
     (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q973) q974
   have q978 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q979 := Oom.fuse_left _ _ _ _ _ _ q978 (Oom.L (width SignType)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q980 := Oom.fuse_cancel _ _ _ _ _ _ q979 (Oom.L (4 * width SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q981 := Oom.fuse_both _ _ _ _ _ _ q980 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q982 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q983 := Oom.fuse_cancel _ _ _ _ _ _ q982 (Oom.L (width SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q984 := Oom.fuse_both _ _ _ _ _ _ q983 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q985 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q986 := Oom.fuse_both _ _ _ _ _ _ q985 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q987 := Oom.fuse_pos _ _ _ _ _ _ q986 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
   have q988 := Oom.fuse_neg _ _ _ _ _ _ q984 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q987
   have q989 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width SignType)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_sign)) q988
   have q990 := Oom.fuse_left _ _ _ _ _ _ q51 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q991 := Oom.fuse_cancel _ _ _ _ _ _ q990 (Oom.L (width SignType)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q992 := Oom.fuse_both _ _ _ _ _ _ q991 Oom.dotU (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 1) rfl
   have q993 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q994 := Oom.fuse_both _ _ _ _ _ _ q993 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q995 := Oom.fuse_pos _ _ _ _ _ _ q994 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4 rfl 2 (@Eq.refl Bool true)))
   have q996 := Oom.fuse_pos _ _ _ _ _ _ q992 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q995 (Oom.FM.Forward.toHolds _ _ q989)
   have q997 := Oom.fuse_neg _ _ _ _ _ _ q981 rfl rfl rfl false false q996
   have q998 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
   have q999 := Oom.fuse_cancel _ _ _ _ _ _ q998 (Oom.L (4 * width SignType)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1000 := Oom.fuse_both _ _ _ _ _ _ q999 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 0) rfl
   have q1001 := Oom.fuse_neg _ _ _ _ _ _ q1000 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
   let q1003 := Oom.L q20
   let q1004 := Oom.dot (Int.negSucc 1000130) Oom.dotU (Oom.dot (Int.ofNat 1) q1003 q211)
   have q1012 := Oom.fuse_left _ _ _ _ _ _ q274 q944 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1013 := Oom.fuse_cancel _ _ _ _ _ _ q1012 q1003 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1014 := Oom.fuse_both _ _ _ _ _ _ q1013 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000130) (Int.negSucc 1000129) (@Eq.refl ℤ (Int.negSucc 1000129))
   have q1016 := Oom.fuse_left _ _ _ _ _ _ q274 (Oom.L (4 * width SignType)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1017 := Oom.fuse_cancel _ _ _ _ _ _ q1016 q1003 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1018 := Oom.fuse_both _ _ _ _ _ _ q1017 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000130) (Int.negSucc 1000129) (@Eq.refl ℤ (Int.negSucc 1000129))
   have q1021 := fun (q1002 : Oom.Miss true q315 → Oom.Miss true q1004 → False) (q1005 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1003 (Oom.dot (Int.ofNat 1) q944 Oom.dotZ))) → Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1003 (Oom.dot (Int.ofNat 1) (Oom.L (4 * width SignType)) Oom.dotZ))) → False) (q1006 : Oom.Miss true q315) (q1007 : Oom.Miss true q947) (q1008 : Oom.Miss true (Oom.dot
     (Int.negSucc 1000129) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (4 * width SignType)) q211))) => have q1010 := (fun (q1009 : Oom.Miss true q1004) => q1002 q1006 q1009 :); have q1020 := (fun (q1011 : Oom.Holds true q1004) =>
     have q1015 := (Oom.fuse_pos _ _ _ _ _ _ q1014 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1007 q1011 :); have q1019 := (Oom.fuse_pos _ _ _ _ _ _ q1018 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1008 q1011 :); (q1005 q1015 q1019 :) :); (Oom.pivot _ _ q1010 q1020 :)
   let q1023 := Oom.L q23
   let q1024 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1023 (Oom.dot (Int.ofNat 1) q1003 Oom.dotZ))
   have q1031 := Oom.fuse_right _ _ _ _ _ _ q589 q1003 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1032 := Oom.fuse_cancel _ _ _ _ _ _ q1031 q1023 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1033 := Oom.fuse_both _ _ _ _ _ _ q1032 Oom.dotU (Int.negSucc 1000130) (Int.ofNat 0) (Int.negSucc 1000130) (@Eq.refl ℤ (Int.negSucc 1000130))
   have q1036 := fun (q1022 : Oom.Miss false q1024 → False) (q1025 : Oom.Miss true q315 → Oom.Miss true (Oom.dot (Int.negSucc 1000130) Oom.dotU (Oom.dot (Int.ofNat 1) q1023 q211)) → False) (q1026 : Oom.Miss true q315)
     (q1027 : Oom.Miss true q1004) => have q1029 := (fun (q1028 : Oom.Miss false q1024) => q1022 q1028 :); have q1035 := (fun (q1030 : Oom.Holds false q1024) => have q1034 := (Oom.fuse_pos _ _ _ _ _ _ q1033 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1027 q1030 :); (q1025 q1026 q1034 :) :); (Oom.pivot _ _ q1029 q1035 :)
   have q1037 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q23))
   let q1038 := peak fun (i : Fin k) => if h : i.val < Nat.card I then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)
   have q1039 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card (Fin k) * q1038))
   have q1047 := fun (q1040 : Fin k) => have q1041 := (@dite_up (q1040.val < Nat.card I) (Nat.decLt q1040.val (Nat.card I)) (fun h => 0) (fun h => 0) :); have q1043 := (fun (q1042 : PLift (q1040.val < Nat.card I)) => Nat.le_refl 0 :);
     have q1045 := (fun (q1044 : PLift ¬q1040.val < Nat.card I) => Nat.le_refl 0 :); have q1046 := (Oom.Push.maxi _ _ _ _ (peak_le q1043) (peak_le q1045) :); (Nat.le_trans q1041 q1046 :)
   have q1048 := Oom.fuse_cancel _ _ _ _ _ _ q413 (Oom.L (max 0 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1049 := Oom.fuse_both _ _ _ _ _ _ q1048 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1050 := Oom.fuse_neg _ _ _ _ _ _ q1049 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q419
   have q1051 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max 0 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (max 0 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ (max 0 0))) q1050 q1050
   have q1052 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.L (max 0 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1053 := Oom.fuse_both _ _ _ _ _ _ q1052 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1054 := Oom.fuse_pos _ _ _ _ _ _ q1053 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1051)
   have q1055 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.L (max 0 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1056 := Oom.fuse_cancel _ _ _ _ _ _ q1055 (Oom.L q1038) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1057 := Oom.fuse_both _ _ _ _ _ _ q1056 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1058 := Oom.fuse_neg _ _ _ _ _ _ q1057 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1054
   have q1059 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1038) (Oom.dot (Int.ofNat 1) (Oom.L (max 0 0)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q1047)) q1058
   have q1060 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.L q1038) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1061 := Oom.fuse_both _ _ _ _ _ _ q1060 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1062 := Oom.fuse_pos _ _ _ _ _ _ q1061 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1059)
   let q1063 := Oom.L (Nat.card (Fin k) * q1038)
   let q1064 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1063 Oom.dotZ)
   have q1065 := Oom.FM.Forward.constImp (Oom.Miss false q1064) _ q1062
   have q1066 := Oom.FM.Forward.lift2 (Oom.Miss false q1064) _ _ (And.right (And.right q1039)) (@Oom.FM.Forward.trivialImp _) q1065
   have q1067 := Oom.fuse_cancel _ _ _ _ _ _ q51 q1063 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1068 := Oom.fuse_both _ _ _ _ _ _ q1067 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1069 := Oom.fuse_pos _ _ _ _ _ _ q1068 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1066)
   have q1070 := Oom.fuse_left _ _ _ _ _ _ q69 q1063 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1071 := @Oom.L (@Finset.sum (Fin k) ℕ _ (@Finset.univ (Fin k) (Fintype.ofFinite (Fin k))) (fun i => if h : i.val < Nat.card I then 0 else 0))
   have q1072 := Oom.fuse_cancel _ _ _ _ _ _ q1070 q1071 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1073 := Oom.fuse_both _ _ _ _ _ _ q1072 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1074 := Oom.fuse_neg _ _ _ _ _ _ q1073 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1069
   have q1075 := @Oom.sum_bound (Fin k) (Fintype.ofFinite (Fin k)) (fun i => if h : i.val < Nat.card I then 0 else 0)
   have q1076 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1071 (Oom.dot (Int.ofNat 1) q1063 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1075) q1074
   have q1077 := Oom.fuse_cancel _ _ _ _ _ _ q51 q1071 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1078 := Oom.fuse_both _ _ _ _ _ _ q1077 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1079 := Oom.fuse_pos _ _ _ _ _ _ q1078 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1076)
   have q1080 := Oom.fuse_left _ _ _ _ _ _ q69 q1071 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1081 := Oom.fuse_cancel _ _ _ _ _ _ q1080 (Oom.L q22) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1082 := Oom.fuse_both _ _ _ _ _ _ q1081 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1083 := Oom.fuse_neg _ _ _ _ _ _ q1082 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1079
   have q1084 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q22) (Oom.dot (Int.ofNat 1) q1071 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q22 _ (@Oom.eq_le q22 _ rfl)) q1083
   have q1085 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.L q22) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1086 := Oom.fuse_both _ _ _ _ _ _ q1085 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1087 := Oom.fuse_pos _ _ _ _ _ _ q1086 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1084)
   have q1088 := Oom.FM.Forward.constImp (Oom.Miss false q1024) _ q1087
   have q1089 := Oom.FM.Forward.lift2 (Oom.Miss false q1024) _ _ (And.left q1037) (@Oom.FM.Forward.trivialImp _) q1088
   let q1091 := Oom.L q24
   let q1092 := Oom.dot (Int.negSucc 1000131) Oom.dotU (Oom.dot (Int.ofNat 1) q1091 q211)
   have q1098 := Oom.fuse_left _ _ _ _ _ _ q274 q312 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1099 := Oom.fuse_cancel _ _ _ _ _ _ q1098 q1091 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1100 := Oom.fuse_both _ _ _ _ _ _ q1099 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000131) (Int.negSucc 1000130) (@Eq.refl ℤ (Int.negSucc 1000130))
   have q1102 := Oom.fuse_left _ _ _ _ _ _ q274 q1023 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1103 := Oom.fuse_cancel _ _ _ _ _ _ q1102 q1091 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1104 := Oom.fuse_both _ _ _ _ _ _ q1103 Oom.dotU (Int.ofNat 1) (Int.negSucc 1000131) (Int.negSucc 1000130) (@Eq.refl ℤ (Int.negSucc 1000130))
   have q1108 := fun (q1090 : Oom.Miss true q1092 → False) (q1093 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1091 (Oom.dot (Int.ofNat 1) q312 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1091 (Oom.dot (Int.ofNat 1) q1023 Oom.dotZ))) → False) (q1094 : Oom.Miss true q315) (q1095 : Oom.Miss true (Oom.dot (Int.negSucc 1000130) Oom.dotU (Oom.dot (Int.ofNat 1) q1023 q211))) => have q1106 := (fun
     (q1097 : Oom.Holds true q1092) => have q1101 := (Oom.fuse_pos _ _ _ _ _ _ q1100 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1094 q1097 :); have q1105 := (Oom.fuse_pos _ _ _ _ _ _ q1104 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1095 q1097 :); (q1093 q1101 q1105 :) :); (Oom.pivot _ _ (fun (q1096 : Oom.Miss true q1092) => q1090 q1096) q1106 :)
   let q1110 := Oom.L q5
   let q1111 := Oom.dot (Int.negSucc 0) q1110 Oom.dotZ
   let q1112 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1091 q1111)
   have q1115 := Oom.fuse_right _ _ _ _ _ _ q69 q87 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1116 := Oom.fuse_right _ _ _ _ _ _ q1115 q208 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1117 := Oom.fuse_left _ _ _ _ _ _ q1116 q1110 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1118 := Oom.fuse_cancel _ _ _ _ _ _ q1117 q1091 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1119 := Oom.fuse_both _ _ _ _ _ _ q1118 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000131) (Int.ofNat 1000132) rfl
   have q1120 := Oom.fuse_cancel _ _ _ _ _ _ q51 q87 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1121 := Oom.fuse_cancel _ _ _ _ _ _ q1120 q208 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1122 := Oom.fuse_cancel _ _ _ _ _ _ q1121 q1110 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1123 := Oom.fuse_both _ _ _ _ _ _ q1122 Oom.dotU (Int.ofNat 1000132) (Int.negSucc 1000131) (Int.ofNat 0) rfl
   have q1124 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q5))
   let q1125 := Oom.L q3
   have q1126 := Oom.fuse_left _ _ _ _ _ _ q1116 q336 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1127 := Oom.fuse_left _ _ _ _ _ _ q1126 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1128 := Oom.fuse_cancel _ _ _ _ _ _ q1127 q1125 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1129 := Oom.fuse_both _ _ _ _ _ _ q1128 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000131) (Int.ofNat 1000132) (@Eq.refl ℤ (Int.ofNat 1000132))
   have q1130 := Oom.fuse_left _ _ _ _ _ _ q51 q87 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1131 := Oom.fuse_left _ _ _ _ _ _ q1130 q208 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1132 := Oom.fuse_left _ _ _ _ _ _ q1131 q336 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1133 := Oom.fuse_cancel _ _ _ _ _ _ q1132 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1134 := Oom.fuse_both _ _ _ _ _ _ q1133 Oom.dotU (Int.ofNat 1000132) (Int.negSucc 31) (Int.ofNat 1000100) rfl
   have q1137 := fun (q1135 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q336 q349))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ q2 rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q346 q336 _ q349 rfl) q1135)
   have q1142 := fun (q1138 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q346 (Oom.dot (Int.negSucc 0) q208 q358)))) (q1139 : Oom.Miss false q359) (q1140 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q208 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q346 _ _ _ (@Oom.Order.step _ _ q347 q208 _ q358 rfl) rfl) q1138) q1139 q1140
   have q1143 := Oom.fuse_left _ _ _ _ _ _ q1115 q347 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1144 := Oom.fuse_cancel _ _ _ _ _ _ q1143 q208 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1145 := Oom.fuse_cancel _ _ _ _ _ _ q1144 q346 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1146 := Oom.fuse_both _ _ _ _ _ _ q1145 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000099) (Int.ofNat 1000100) (@Eq.refl ℤ (Int.ofNat 1000100))
   have q1151 := fun (q1147 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q347 (Oom.dot (Int.negSucc 0) q87 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000100)) Oom.dotZ)))) :)) (q1148 : (Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000100)) Oom.dotZ)) :)) (q1149 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q91)) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
     (@Oom.Order.ins _ q347 _ _ _ (@Oom.Order.step _ _ _ q87 _ _ rfl) rfl) q1147) q1148 q1149
   have q1152 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.L (2 ^ shield 1000100) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1153 := Oom.fuse_cancel _ _ _ _ _ _ q1152 q87 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1154 := Oom.fuse_cancel _ _ _ _ _ _ q1153 q347 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1155 := Oom.fuse_both _ _ _ _ _ _ q1154 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000099) (Int.ofNat 1000100) (@Eq.refl ℤ (Int.ofNat 1000100))
   have q1156 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 1000100 :))
   have q1157 := And.right (Oom.Laws.V_num _ _ (shield_eq 1000100))
   have q1158 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 1000099) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000100)) Oom.dotZ)) q1157
   have q1159 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.V (shield 1000100)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1160 := Oom.fuse_both _ _ _ _ _ _ q1159 Oom.dotU (Int.ofNat 1000100) (Int.negSucc 1000099) (Int.ofNat 0) rfl
   have q1161 := Oom.fuse_pos _ _ _ _ _ _ q1160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1158
   have q1162 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.V (shield 1000100)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1163 := Oom.fuse_cancel _ _ _ _ _ _ q1162 (Oom.L (2 ^ shield 1000100) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1164 := Oom.fuse_both _ _ _ _ _ _ q1163 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000099) (Int.ofNat 1000100) (@Eq.refl ℤ (Int.ofNat 1000100))
   have q1165 := Oom.fuse_neg _ _ _ _ _ _ q1164 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1161
   have q1166 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1000100)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000100)) Oom.dotZ))) :) _ q1156 q1165
   have q1167 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.L (2 ^ shield 1000100) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1168 := Oom.fuse_both _ _ _ _ _ _ q1167 Oom.dotU (Int.ofNat 1000100) (Int.negSucc 1000099) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1169 := Oom.fuse_pos _ _ _ _ _ _ q1168 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1166)
   have q1170 := Oom.fuse_neg _ _ _ _ _ _ q1155 rfl rfl rfl false false q1169
   let q1171 := Oom.dot (Int.negSucc 1000099) Oom.dotU (Oom.dot (Int.ofNat 1) q347 q91)
   have q1172 := Oom.fuse_cancel _ _ _ _ _ _ q381 (Oom.L (2 ^ shield 1000100) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1173 := Oom.fuse_both _ _ _ _ _ _ q1172 Oom.dotU (Int.negSucc 0) (Int.negSucc 1000099) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1000100))
   have q1174 := Oom.fuse_pos _ _ _ _ _ _ q1173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1166)
   have q1175 := Oom.FM.Forward.constImp (Oom.Miss false q1171) _ q1174
   have q1176 := Oom.FM.Forward.lift3 _ _ _ _ q1151 q1170 q1175 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ q89 _ (@Oom.fuse_both _ _ _ q91 q88 _ q340 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q133)))
   have q1177 := Oom.fuse_cancel _ _ _ _ _ _ q1120 q347 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1178 := Oom.fuse_both _ _ _ _ _ _ q1177 Oom.dotU (Int.ofNat 1000100) (Int.negSucc 1000099) (Int.ofNat 0) rfl
   have q1179 := Oom.fuse_pos _ _ _ _ _ _ q1178 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1176)
   have q1180 := Oom.fuse_neg _ _ _ _ _ _ q1146 rfl rfl rfl false false q1179
   let q1181 := Oom.dot (Int.negSucc 1000099) Oom.dotU (Oom.dot (Int.ofNat 1) q346 q211)
   have q1182 := Oom.fuse_cancel _ _ _ _ _ _ q273 q347 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1183 := Oom.fuse_both _ _ _ _ _ _ q1182 Oom.dotU (Int.negSucc 0) (Int.negSucc 1000099) (Int.negSucc 1000100) rfl
   have q1184 := Oom.fuse_pos _ _ _ _ _ _ q383 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q133)
   have q1185 := Oom.fuse_pos _ _ _ _ _ _ q1183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1184 (Oom.FM.Forward.toHolds _ _ q1176)
   have q1186 := Oom.FM.Forward.constImp (Oom.Miss false q1181) _ q1185
   have q1187 := Oom.fuse_right _ _ _ _ _ _ q51 q135 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1188 := Oom.fuse_cancel _ _ _ _ _ _ q1187 q208 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1189 := Oom.fuse_both _ _ _ _ _ _ q1188 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1190 := Oom.fuse_cancel _ _ _ _ _ _ q51 q135 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1191 := Oom.fuse_both _ _ _ _ _ _ q1190 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1192 := Oom.fuse_pos _ _ _ _ _ _ q1191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q178)
   have q1193 := Oom.fuse_pos _ _ _ _ _ _ q1189 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1192 q395
   have q1194 := Oom.FM.Forward.constImp (Oom.Miss false q1181) _ q1193
   have q1195 := Oom.FM.Forward.lift3 _ _ _ _ q1142 q1180 q1186 q1194
   have q1196 := Oom.fuse_cancel _ _ _ _ _ _ q1121 q346 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1197 := Oom.fuse_both _ _ _ _ _ _ q1196 Oom.dotU (Int.ofNat 1000100) (Int.negSucc 1000099) (Int.ofNat 0) rfl
   have q1198 := Oom.fuse_pos _ _ _ _ _ _ q1197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1195)
   have q1199 := Oom.fuse_left _ _ _ _ _ _ q1116 q346 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1200 := Oom.fuse_cancel _ _ _ _ _ _ q1199 q336 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1201 := Oom.fuse_both _ _ _ _ _ _ q1200 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000099) (Int.ofNat 1000100) (@Eq.refl ℤ (Int.ofNat 1000100))
   have q1202 := Oom.fuse_neg _ _ _ _ _ _ q1201 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1198
   have q1203 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1137 q1202)
   have q1204 := Oom.fuse_cancel _ _ _ _ _ _ q1121 q336 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1205 := Oom.fuse_both _ _ _ _ _ _ q1204 Oom.dotU (Int.ofNat 1000100) (Int.negSucc 1000099) (Int.ofNat 0) rfl
   have q1206 := Oom.fuse_pos _ _ _ _ _ _ q1205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1203
   have q1207 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.V 32) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1208 := Oom.fuse_both _ _ _ _ _ _ q1207 Oom.dotU (Int.ofNat 32) (Int.negSucc 31) (Int.ofNat 0) rfl
   have q1209 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 31) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 32) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 32)))
   have q1210 := Oom.fuse_pos _ _ _ _ _ _ q1208 rfl rfl rfl true _ Oom.miss_zero q1209
   have q1211 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.V 32) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1212 := Oom.fuse_cancel _ _ _ _ _ _ q1211 (Oom.L (2 ^ 32) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1213 := Oom.fuse_both _ _ _ _ _ _ q1212 Oom.dotU (Int.ofNat 0) (Int.negSucc 31) (Int.ofNat 32) rfl
   have q1214 := Oom.fuse_neg _ _ _ _ _ _ q1213 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1210
   have q1215 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 32)) (Oom.dot (Int.negSucc 0) (Oom.V 32) Oom.dotZ))) :) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ 32 :))) q1214
   have q1216 := Oom.fuse_pos _ _ _ _ _ _ q1134 rfl rfl rfl true _ q1206 (Oom.FM.Forward.toHolds _ _ q1215)
   have q1217 := Oom.fuse_neg _ _ _ _ _ _ q1129 rfl rfl rfl false false q1216
   have q1218 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 33)
   have q1219 := Oom.fuse_cancel _ _ _ _ _ _ q1218 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1220 := Oom.fuse_both _ _ _ _ _ _ q1219 Oom.dotU (Int.negSucc 0) (Int.negSucc 31) (Int.negSucc 0) rfl
   have q1221 := Oom.fuse_pos _ _ _ _ _ _ q1220 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1215)
   let q1222 := Oom.dot (Int.negSucc 1000131) Oom.dotU (Oom.dot (Int.ofNat 1) q1125 q211)
   have q1223 := Oom.FM.Forward.constImp (Oom.Miss false q1222) _ q1221
   have q1224 := Oom.fuse_cancel _ _ _ _ _ _ q274 q336 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1225 := Oom.fuse_both _ _ _ _ _ _ q1224 Oom.dotU (Int.negSucc 0) (Int.negSucc 1000099) (Int.negSucc 1000100) rfl
   have q1226 := Oom.fuse_pos _ _ _ _ _ _ q397 rfl rfl rfl false _ q1184 (Oom.FM.Forward.toHolds _ _ q178)
   have q1227 := Oom.fuse_pos _ _ _ _ _ _ q396 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1226 q395
   have q1228 := Oom.fuse_pos _ _ _ _ _ _ q1225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1227 q1203
   have q1229 := Oom.FM.Forward.constImp (Oom.Miss false q1222) _ q1228
   let q1230 := Oom.dot (Int.negSucc 0) q336 Oom.dotZ
   have q1231 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1125 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 32)) q1230))) :) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ 32)) Oom.dotZ)) :) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1230)) _ (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q3)) q1217 q1223 q1229
   have q1232 := Oom.fuse_cancel _ _ _ _ _ _ q1121 q1125 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1233 := Oom.fuse_both _ _ _ _ _ _ q1232 Oom.dotU (Int.ofNat 1000132) (Int.negSucc 1000131) (Int.ofNat 0) rfl
   have q1234 := Oom.fuse_pos _ _ _ _ _ _ q1233 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1231)
   have q1235 := Oom.fuse_left _ _ _ _ _ _ q1116 q1125 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1236 := Oom.fuse_cancel _ _ _ _ _ _ q1235 q1110 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1237 := Oom.fuse_both _ _ _ _ _ _ q1236 Oom.dotU (Int.ofNat 0) (Int.negSucc 1000131) (Int.ofNat 1000132) (@Eq.refl ℤ (Int.ofNat 1000132))
   have q1238 := Oom.fuse_neg _ _ _ _ _ _ q1237 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1234
   have q1239 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1110 (Oom.dot (Int.negSucc 0) q1125 Oom.dotZ)))) _ q1124 q1238
   have q1240 := Oom.fuse_pos _ _ _ _ _ _ q1123 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1239)
   have q1241 := Oom.fuse_neg _ _ _ _ _ _ q1119 rfl rfl rfl true true q1240
   have q1242 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q24))
   have q1244 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q20))
   have q1247 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q18))
   have q1249 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q17))
   have q1253 := fun (q1250 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q881 (Oom.dot (Int.ofNat 1) q858 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ))))) (q1251 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q881 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q16)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q881 _ _ _ (@Oom.Order.step _ _ _ q858 _ _ rfl) rfl) q1250) q1251
   have q1256 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q759 + 1)))
   have q1259 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q645 + 1)))
   have q1265 := fun (q1262 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q552 (Oom.dot (Int.ofNat 1) q528 (Oom.dot (Int.ofNat 1) q486 Oom.dotZ))))) (q1263 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q552 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q11)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q552 _ _ _ (@Oom.Order.step _ _ q486 q528 _ _ rfl) rfl) q1262) q1263
   have q1266 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + q10)))
   let q1271 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 32)) (Oom.dot (Int.negSucc 0) q251 Oom.dotZ)
   have q1281 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 23)
   have q1282 := Oom.fuse_cancel _ _ _ _ _ _ q1281 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1283 := Oom.fuse_both _ _ _ _ _ _ q1282 Oom.dotU (Int.ofNat 9) (Int.negSucc 31) (Int.negSucc 0) rfl
   have q1285 := Oom.fuse_left _ _ _ _ _ _ q1131 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1286 := Oom.fuse_cancel _ _ _ _ _ _ q1285 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1287 := Oom.fuse_both _ _ _ _ _ _ q1286 Oom.dotU (Int.ofNat 1000101) (Int.negSucc 31) (Int.ofNat 1000069) rfl
   have q1289 := Oom.fuse_left _ _ _ _ _ _ q52 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1290 := Oom.fuse_cancel _ _ _ _ _ _ q1289 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1291 := Oom.fuse_both _ _ _ _ _ _ q1290 Oom.dotU (Int.ofNat 9) (Int.negSucc 31) (Int.negSucc 22) rfl
   have q1293 := Oom.fuse_left _ _ _ _ _ _ q51 q180 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1294 := Oom.fuse_left _ _ _ _ _ _ q1293 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1295 := Oom.fuse_cancel _ _ _ _ _ _ q1294 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1296 := Oom.fuse_both _ _ _ _ _ _ q1295 Oom.dotU (Int.ofNat 9) (Int.negSucc 31) (Int.negSucc 22) rfl
   have q1298 := Oom.fuse_left _ _ _ _ _ _ q112 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1299 := Oom.fuse_cancel _ _ _ _ _ _ q1298 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1300 := Oom.fuse_both _ _ _ _ _ _ q1299 Oom.dotU (Int.ofNat 16) (Int.negSucc 31) (Int.negSucc 15) rfl
   have q1302 := Oom.fuse_left _ _ _ _ _ _ q107 q180 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1303 := Oom.fuse_left _ _ _ _ _ _ q1302 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1304 := Oom.fuse_cancel _ _ _ _ _ _ q1303 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1305 := Oom.fuse_both _ _ _ _ _ _ q1304 Oom.dotU (Int.ofNat 16) (Int.negSucc 31) (Int.negSucc 15) rfl
   have q1307 := Oom.fuse_cancel _ _ _ _ _ _ q794 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1308 := Oom.fuse_both _ _ _ _ _ _ q1307 Oom.dotU (Int.ofNat 5) (Int.negSucc 31) (Int.negSucc 26) (@Eq.refl ℤ (Int.negSucc 26))
   have q1313 := fun (q1269 : (Oom.Miss false (Oom.dot (Int.negSucc 31) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 32)) Oom.dotZ)) → False :)) (q1270 : (Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 32)) Oom.dotZ)) → Oom.Miss false q255 → Oom.Miss true (Oom.dot (Int.ofNat 1000101) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 32)) q257)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q1271) → Oom.Miss true (Oom.dot
     (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 32)) q258)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 32)) q260)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ 32)) q261)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 32)) q263)) → False :)) (q1272 : Oom.Miss false q255) (q1273 : Oom.Miss true (Oom.dot
     (Int.ofNat 1000069) Oom.dotU q257)) (q1274 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU q258)) (q1275 : Oom.Miss true (Oom.dot (Int.negSucc 22) Oom.dotU q260)) (q1276 : Oom.Miss true (Oom.dot (Int.negSucc 15) Oom.dotU q261))
     (q1277 : Oom.Miss true (Oom.dot (Int.negSucc 15) Oom.dotU q263)) => have q1279 := (fun (q1278 : (Oom.Miss false (Oom.dot (Int.negSucc 31) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 32)) Oom.dotZ)) :)) => q1269 q1278 :);
     have q1309 := (Oom.weaken true false (Int.negSucc 26) (Int.negSucc 0) (Oom.dot (Int.negSucc 0) q251 Oom.dotZ) rfl q1272 :); have q1312 := (fun (q1280 : (Oom.Holds false (Oom.dot (Int.negSucc 31) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
     (2 ^ 32)) Oom.dotZ)) :)) => have q1284 := (Oom.fuse_pos _ _ _ _ _ _ q1283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1280 :);
     have q1288 := (Oom.fuse_pos _ _ _ _ _ _ q1287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1273 q1280 :); have q1292 := (Oom.fuse_pos _ _ _ _ _ _ q1291 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1274 q1280 :); have q1297 := (Oom.fuse_pos _ _ _ _ _ _ q1296 rfl rfl rfl true _ q1275 q1280 :); have q1301 := (Oom.fuse_pos _ _ _ _ _ _ q1300 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1276 q1280 :); have q1306 := (Oom.fuse_pos _ _ _ _ _ _ q1305 rfl rfl rfl true _ q1277 q1280 :); have q1310 := (Oom.fuse_pos _ _ _ _ _ _ q1308 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1309 q1280 :); (q1270 q1284 q1272 q1288 q1310 q1292 q1297 q1301 q1306 :) :); (Oom.pivot _ _ q1279 q1312 :)
   let q1315 := Oom.L q4
   let q1316 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1315 q1271)
   let q1318 := Oom.dot (Int.negSucc 0) q1315 Oom.dotZ
   have q1331 := Oom.fuse_right _ _ _ _ _ _ q1131 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1332 := Oom.fuse_right _ _ _ _ _ _ q1331 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1333 := Oom.fuse_cancel _ _ _ _ _ _ q1332 q1315 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1334 := Oom.fuse_both _ _ _ _ _ _ q1333 Oom.dotU (Int.ofNat 1000101) (Int.ofNat 0) (Int.ofNat 1000101) (@Eq.refl ℤ (Int.ofNat 1000101))
   have q1336 := Oom.fuse_right _ _ _ _ _ _ q51 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1337 := Oom.fuse_right _ _ _ _ _ _ q1336 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1338 := Oom.fuse_cancel _ _ _ _ _ _ q1337 q1315 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1339 := Oom.fuse_both _ _ _ _ _ _ q1338 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
   have q1341 := Oom.fuse_right _ _ _ _ _ _ q52 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1342 := Oom.fuse_right _ _ _ _ _ _ q1341 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1343 := Oom.fuse_cancel _ _ _ _ _ _ q1342 q1315 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1344 := Oom.fuse_both _ _ _ _ _ _ q1343 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q1346 := Oom.fuse_cancel _ _ _ _ _ _ q51 q251 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1347 := Oom.fuse_right _ _ _ _ _ _ q1346 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1348 := Oom.fuse_cancel _ _ _ _ _ _ q1347 q1315 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1349 := Oom.fuse_both _ _ _ _ _ _ q1348 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q1351 := Oom.fuse_right _ _ _ _ _ _ q1293 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1352 := Oom.fuse_right _ _ _ _ _ _ q1351 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1353 := Oom.fuse_cancel _ _ _ _ _ _ q1352 q1315 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1354 := Oom.fuse_both _ _ _ _ _ _ q1353 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q1356 := Oom.fuse_right _ _ _ _ _ _ q112 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1357 := Oom.fuse_right _ _ _ _ _ _ q1356 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1358 := Oom.fuse_cancel _ _ _ _ _ _ q1357 q1315 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1359 := Oom.fuse_both _ _ _ _ _ _ q1358 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
   have q1361 := Oom.fuse_right _ _ _ _ _ _ q1302 q251 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1362 := Oom.fuse_right _ _ _ _ _ _ q1361 (Oom.L (2 ^ 32) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1363 := Oom.fuse_cancel _ _ _ _ _ _ q1362 q1315 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1364 := Oom.fuse_both _ _ _ _ _ _ q1363 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
   have q1367 := fun (q1314 : (Oom.Miss false q1316 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 32)) Oom.dotZ)) → Oom.Miss false q255 → False :)) (q1317 : Oom.Miss true (Oom.dot
     (Int.ofNat 1000101) Oom.dotU (Oom.dot (Int.negSucc 0) q1315 q256)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q1318) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q1315 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q1315 q761)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q1315 q259)) → Oom.Miss true (Oom.dot
     (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q1315 q63)) → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q1315 q262)) → False) (q1319 : (Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.L (2 ^ 32)) Oom.dotZ)) :)) (q1320 : Oom.Miss false q255) (q1321 : (Oom.Miss true (Oom.dot (Int.ofNat 1000101) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 32)) q257)) :)) (q1322 : Oom.Miss true (Oom.dot
     (Int.ofNat 5) Oom.dotU q1271)) (q1323 : (Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 32)) q258)) :)) (q1324 : (Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 32)) q260)) :)) (q1325 : (Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 32)) q261)) :)) (q1326 : (Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (2 ^ 32)) q263)) :)) => have q1328 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 9) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 32)) Oom.dotZ :) rfl q1319 :); have q1329 := (fun (q1327 : Oom.Miss false q1316) =>
     q1314 q1327 q1328 q1320 :); have q1366 := (fun (q1330 : Oom.Holds false q1316) => have q1335 := (Oom.fuse_pos _ _ _ _ _ _ q1334 rfl rfl rfl true _ q1321 q1330 :);
     have q1340 := (Oom.fuse_pos _ _ _ _ _ _ q1339 rfl rfl rfl true _ q1322 q1330 :); have q1345 := (Oom.fuse_pos _ _ _ _ _ _ q1344 rfl rfl rfl true _ q1323 q1330 :);
     have q1350 := (Oom.fuse_pos _ _ _ _ _ _ q1349 rfl rfl rfl true _ q1319 q1330 :); have q1355 := (Oom.fuse_pos _ _ _ _ _ _ q1354 rfl rfl rfl true _ q1324 q1330 :);
     have q1360 := (Oom.fuse_pos _ _ _ _ _ _ q1359 rfl rfl rfl true _ q1325 q1330 :); have q1365 := (Oom.fuse_pos _ _ _ _ _ _ q1364 rfl rfl rfl true _ q1326 q1330 :); (q1317 q1335 q1340 q1345 q1350 q1355 q1360 q1365 :) :);
     (Oom.pivot _ _ q1329 q1366 :)
   let q1369 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1110 q1318)
   let q1371 := Oom.dot (Int.ofNat 5) Oom.dotU q1111
   let q1372 := Oom.dot (Int.negSucc 0) q1110 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
   let q1373 := Oom.dot (Int.ofNat 9) Oom.dotU q1372
   let q1374 := Oom.dot (Int.negSucc 0) q1110 q761
   let q1375 := Oom.dot (Int.ofNat 9) Oom.dotU q1374
   let q1376 := Oom.dot (Int.negSucc 0) q1110 q259
   let q1377 := Oom.dot (Int.ofNat 9) Oom.dotU q1376
   let q1378 := Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q1110 q63)
   let q1379 := Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q1110 q262)
   have q1390 := Oom.fuse_right _ _ _ _ _ _ q1131 q1315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1391 := Oom.fuse_cancel _ _ _ _ _ _ q1390 q1110 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1392 := Oom.fuse_both _ _ _ _ _ _ q1391 Oom.dotU (Int.ofNat 1000101) (Int.ofNat 0) (Int.ofNat 1000101) (@Eq.refl ℤ (Int.ofNat 1000101))
   have q1394 := Oom.fuse_right _ _ _ _ _ _ q51 q1315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1395 := Oom.fuse_cancel _ _ _ _ _ _ q1394 q1110 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1396 := Oom.fuse_both _ _ _ _ _ _ q1395 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
   have q1398 := Oom.fuse_right _ _ _ _ _ _ q52 q1315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1399 := Oom.fuse_cancel _ _ _ _ _ _ q1398 q1110 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1400 := Oom.fuse_both _ _ _ _ _ _ q1399 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q1402 := Oom.fuse_left _ _ _ _ _ _ q51 q251 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1403 := Oom.fuse_right _ _ _ _ _ _ q1402 q1315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1404 := Oom.fuse_cancel _ _ _ _ _ _ q1403 q1110 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1405 := Oom.fuse_both _ _ _ _ _ _ q1404 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q1407 := Oom.fuse_right _ _ _ _ _ _ q1293 q1315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1408 := Oom.fuse_cancel _ _ _ _ _ _ q1407 q1110 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1409 := Oom.fuse_both _ _ _ _ _ _ q1408 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q1411 := Oom.fuse_right _ _ _ _ _ _ q112 q1315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1412 := Oom.fuse_cancel _ _ _ _ _ _ q1411 q1110 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1413 := Oom.fuse_both _ _ _ _ _ _ q1412 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
   have q1415 := Oom.fuse_right _ _ _ _ _ _ q1302 q1315 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1416 := Oom.fuse_cancel _ _ _ _ _ _ q1415 q1110 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1417 := Oom.fuse_both _ _ _ _ _ _ q1416 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
   have q1420 := fun (q1368 : Oom.Miss false q1369 → False) (q1370 : Oom.Miss true (Oom.dot (Int.ofNat 1000101) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1110 q256)) → Oom.Miss true q1371 → Oom.Miss true q1373 → Oom.Miss true q1375 → Oom.Miss true q1377 → Oom.Miss true q1378 → Oom.Miss true q1379 → False) (q1380 : Oom.Miss true (Oom.dot (Int.ofNat 1000101) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1315 q256))) (q1381 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU q1318)) (q1382 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q1315 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))
     (q1383 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q1315 q761))) (q1384 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q1315 q259))) (q1385 : Oom.Miss true (Oom.dot
     (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q1315 q63))) (q1386 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q1315 q262))) => have q1388 := (fun (q1387 : Oom.Miss false q1369) => q1368 q1387 :);
     have q1419 := (fun (q1389 : Oom.Holds false q1369) => have q1393 := (Oom.fuse_pos _ _ _ _ _ _ q1392 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1380 q1389 :); have q1397 := (Oom.fuse_pos _ _ _ _ _ _ q1396
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1381 q1389 :); have q1401 := (Oom.fuse_pos _ _ _ _ _ _ q1400 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1382 q1389 :);
     have q1406 := (Oom.fuse_pos _ _ _ _ _ _ q1405 rfl rfl rfl true _ q1383 q1389 :); have q1410 := (Oom.fuse_pos _ _ _ _ _ _ q1409 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1384 q1389 :);
     have q1414 := (Oom.fuse_pos _ _ _ _ _ _ q1413 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1385 q1389 :); have q1418 := (Oom.fuse_pos _ _ _ _ _ _ q1417 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1386 q1389 :); (q1370 q1393 q1397 q1401 q1406 q1410 q1414 q1418 :) :); (Oom.pivot _ _ q1388 q1419 :)
   have q1421 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q5))
   let q1424 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q312 q1111)
   have q1434 := Oom.fuse_right _ _ _ _ _ _ q51 q87 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1435 := Oom.fuse_right _ _ _ _ _ _ q1434 q208 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1436 := Oom.fuse_left _ _ _ _ _ _ q1435 q1110 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1437 := Oom.fuse_cancel _ _ _ _ _ _ q1436 q312 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1438 := Oom.fuse_both _ _ _ _ _ _ q1437 Oom.dotU (Int.ofNat 1) (Int.ofNat 1000100) (Int.ofNat 1000101) rfl
   have q1442 := fun (q1422 : Oom.Miss false q313 → False) (q1423 : Oom.Miss true q1424 → Oom.Miss true q1371 → Oom.Miss true q1373 → Oom.Miss true q1375 → Oom.Miss true q1377 → Oom.Miss true q1378 → Oom.Miss true q1379 → False)
     (q1425 : Oom.Miss true (Oom.dot (Int.ofNat 1000101) Oom.dotU (Oom.dot (Int.negSucc 0) q1110 q256))) (q1426 : Oom.Miss true q1371) (q1427 : Oom.Miss true q1373) (q1428 : Oom.Miss true q1375) (q1429 : Oom.Miss true q1377)
     (q1430 : Oom.Miss true q1378) (q1431 : Oom.Miss true q1379) => have q1440 := (fun (q1433 : Oom.Holds false q313) => have q1439 := (Oom.fuse_pos _ _ _ _ _ _ q1438 rfl rfl rfl true _ q1425 q1433 :);
     (q1423 q1439 q1426 q1427 q1428 q1429 q1430 q1431 :) :); (Oom.pivot _ _ (fun (q1432 : Oom.Miss false q313) => q1422 q1432) q1440 :)
   have q1454 := Oom.fuse_left _ _ _ _ _ _ q498 q1110 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1455 := Oom.fuse_cancel _ _ _ _ _ _ q1454 q486 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1456 := Oom.fuse_both _ _ _ _ _ _ q1455 Oom.dotU (Int.ofNat 4) (Int.ofNat 12) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
   have q1458 := Oom.fuse_left _ _ _ _ _ _ q191 q180 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1459 := Oom.fuse_left _ _ _ _ _ _ q1458 q1110 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1460 := Oom.fuse_cancel _ _ _ _ _ _ q1459 q486 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1461 := Oom.fuse_both _ _ _ _ _ _ q1460 Oom.dotU (Int.ofNat 4) (Int.ofNat 12) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
   have q1465 := fun (q1443 : Oom.Miss false q487 → False) (q1444 : Oom.Miss true q1424 → Oom.Miss true q1371 → Oom.Miss true q1373 → Oom.Miss true q1375 → Oom.Miss true q1377 → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
     (Int.ofNat 1) q486 q1372)) → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q486 q1376)) → False) (q1445 : Oom.Miss true q1424) (q1446 : Oom.Miss true q1371) (q1447 : Oom.Miss true q1373)
     (q1448 : Oom.Miss true q1375) (q1449 : Oom.Miss true q1377) (q1450 : Oom.Miss true q1378) (q1451 : Oom.Miss true q1379) => have q1463 := (fun (q1453 : Oom.Holds false q487) => have q1457 := (Oom.fuse_pos _ _ _ _ _ _ q1456
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1450 q1453 :); have q1462 := (Oom.fuse_pos _ _ _ _ _ _ q1461 rfl rfl rfl true _ q1451 q1453 :); (q1444 q1445 q1446 q1447 q1448 q1449 q1457 q1462 :) :);
     (Oom.pivot _ _ (fun (q1452 : Oom.Miss false q487) => q1443 q1452) q1463 :)
   let q1467 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q528 (Oom.dot (Int.ofNat 1) q486 q1111))
   have q1479 := Oom.fuse_right _ _ _ _ _ _ q52 q1110 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1480 := Oom.fuse_right _ _ _ _ _ _ q1479 q486 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1481 := Oom.fuse_cancel _ _ _ _ _ _ q1480 q528 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1482 := Oom.fuse_both _ _ _ _ _ _ q1481 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1484 := Oom.fuse_right _ _ _ _ _ _ q1293 q1110 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1485 := Oom.fuse_right _ _ _ _ _ _ q1484 q486 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1486 := Oom.fuse_cancel _ _ _ _ _ _ q1485 q528 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1487 := Oom.fuse_both _ _ _ _ _ _ q1486 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1490 := fun (q1466 : Oom.Miss true q1424 → Oom.Miss true q1371 → Oom.Miss true q1373 → Oom.Miss true q1375 → Oom.Miss true q1377 → Oom.Miss true q1467 → False) (q1468 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q528 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q528 q259)) → False) (q1469 : Oom.Miss true q1424) (q1470 : Oom.Miss true q1371)
     (q1471 : Oom.Miss true q1373) (q1472 : Oom.Miss true q1375) (q1473 : Oom.Miss true q1377) (q1474 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q486 q1372))) (q1475 : Oom.Miss true (Oom.dot
     (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q486 q1376))) => have q1477 := (fun (q1476 : Oom.Miss true q1467) => q1466 q1469 q1470 q1471 q1472 q1473 q1476 :); have q1489 := (fun (q1478 : Oom.Holds true q1467) =>
     have q1483 := (Oom.fuse_pos _ _ _ _ _ _ q1482 rfl rfl rfl false _ q1474 q1478 :); have q1488 := (Oom.fuse_pos _ _ _ _ _ _ q1487 rfl rfl rfl false _ q1475 q1478 :); (q1468 q1483 q1488 :) :); (Oom.pivot _ _ q1477 q1489 :)
   let q1492 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q552 q1111)
   have q1503 := Oom.fuse_right _ _ _ _ _ _ q51 q1110 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1504 := Oom.fuse_left _ _ _ _ _ _ q1503 q486 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1505 := Oom.fuse_left _ _ _ _ _ _ q1504 q528 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1506 := Oom.fuse_cancel _ _ _ _ _ _ q1505 q552 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1507 := Oom.fuse_both _ _ _ _ _ _ q1506 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) rfl
   have q1510 := Oom.fuse_cancel _ _ _ _ _ _ q1503 q552 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1511 := Oom.fuse_both _ _ _ _ _ _ q1510 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) rfl
   have q1514 := fun (q1491 : Oom.Miss true q1424 → Oom.Miss true q1371 → Oom.Miss true q1492 → Oom.Miss true q1373 → Oom.Miss true q1375 → Oom.Miss true q1377 → False) (q1493 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q552 (Oom.dot (Int.ofNat 1) q528 (Oom.dot (Int.ofNat 1) q486 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q552 Oom.dotZ)) → False) (q1494 : Oom.Miss true q1424)
     (q1495 : Oom.Miss true q1371) (q1496 : Oom.Miss true q1373) (q1497 : Oom.Miss true q1375) (q1498 : Oom.Miss true q1377) (q1499 : Oom.Miss true q1467) => have q1501 := (fun (q1500 : Oom.Miss true q1492) =>
     q1491 q1494 q1495 q1500 q1496 q1497 q1498 :); have q1509 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 5) q1111 rfl q1495 :); have q1513 := (fun (q1502 : Oom.Holds true q1492) =>
     have q1508 := (Oom.fuse_pos _ _ _ _ _ _ q1507 rfl rfl rfl false _ q1499 q1502 :); have q1512 := (Oom.fuse_pos _ _ _ _ _ _ q1511 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1509 q1502 :);
     (q1493 q1508 q1512 :) :); (Oom.pivot _ _ q1501 q1513 :)
   let q1517 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q576 q1111)
   have q1526 := Oom.fuse_left _ _ _ _ _ _ q51 q1110 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1527 := Oom.fuse_right _ _ _ _ _ _ q1526 q552 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1528 := Oom.fuse_cancel _ _ _ _ _ _ q1527 q576 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1529 := Oom.fuse_both _ _ _ _ _ _ q1528 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1533 := fun (q1515 : Oom.Miss false q578 → False) (q1516 : Oom.Miss true q1424 → Oom.Miss true q1371 → Oom.Miss true q1517 → Oom.Miss true q1373 → Oom.Miss true q1375 → Oom.Miss true q1377 → False) (q1518 : Oom.Miss true q1424)
     (q1519 : Oom.Miss true q1371) (q1520 : Oom.Miss true q1492) (q1521 : Oom.Miss true q1373) (q1522 : Oom.Miss true q1375) (q1523 : Oom.Miss true q1377) => have q1531 := (fun (q1525 : Oom.Holds false q578) =>
     have q1530 := (Oom.fuse_pos _ _ _ _ _ _ q1529 rfl rfl rfl true _ q1520 q1525 :); (q1516 q1518 q1519 q1530 q1521 q1522 q1523 :) :); (Oom.pivot _ _ (fun (q1524 : Oom.Miss false q578) => q1515 q1524) q1531 :)
   let q1536 := Oom.dot (Int.ofNat 4) Oom.dotU q1372
   let q1537 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q1374)
   let q1538 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q1372)
   have q1549 := Oom.fuse_left _ _ _ _ _ _ q1402 q1110 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1550 := Oom.fuse_cancel _ _ _ _ _ _ q1549 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1551 := Oom.fuse_both _ _ _ _ _ _ q1550 Oom.dotU (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 9) rfl
   have q1553 := Oom.fuse_left _ _ _ _ _ _ q52 q1110 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1554 := Oom.fuse_cancel _ _ _ _ _ _ q1553 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1555 := Oom.fuse_both _ _ _ _ _ _ q1554 Oom.dotU (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 9) rfl
   have q1557 := Oom.fuse_left _ _ _ _ _ _ q1293 q1110 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1558 := Oom.fuse_cancel _ _ _ _ _ _ q1557 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1559 := Oom.fuse_both _ _ _ _ _ _ q1558 Oom.dotU (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 9) rfl
   have q1562 := fun (q1534 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ)) → False)
     (q1535 : Oom.Miss true q1424 → Oom.Miss true q1371 → Oom.Miss true q1517 → Oom.Miss true q1536 → Oom.Miss true q1537 → Oom.Miss true q1538 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 16) q1376)) → False) (q1539 : Oom.Miss true q1424) (q1540 : Oom.Miss true q1371) (q1541 : Oom.Miss true q1517) (q1542 : Oom.Miss true q1373) (q1543 : Oom.Miss true q1375) (q1544 : Oom.Miss true q1377) => have q1546 := (fun
     (q1545 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => q1534 q1545 :); have q1548 := (Oom.weaken true true (Int.ofNat 4) (Int.ofNat 9) q1372 rfl q1542 :); have q1561 := (fun
     (q1547 : Oom.Holds false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => have q1552 := (Oom.fuse_pos _ _ _ _ _ _ q1551 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1543 q1547 :); have q1556 := (Oom.fuse_pos _ _ _ _ _ _ q1555 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1542 q1547 :); have q1560 := (Oom.fuse_pos _ _ _ _ _ _ q1559
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1544 q1547 :); (q1535 q1539 q1540 q1541 q1548 q1552 q1556 q1560 :) :); (Oom.pivot _ _ q1546 q1561 :)
   let q1565 := Oom.dot (Int.ofNat 1) (Oom.L 16) q1111
   have q1575 := Oom.fuse_right _ _ _ _ _ _ q51 q180 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1576 := Oom.fuse_left _ _ _ _ _ _ q1575 q1110 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1577 := Oom.fuse_left _ _ _ _ _ _ q1576 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1578 := Oom.fuse_cancel _ _ _ _ _ _ q1577 q646 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1579 := Oom.fuse_both _ _ _ _ _ _ q1578 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
   have q1583 := fun (q1563 : Oom.Miss false q647 → False) (q1564 : Oom.Miss true q1424 → Oom.Miss true q1371 → Oom.Miss true q1517 → Oom.Miss true q1536 → Oom.Miss true q1537 → Oom.Miss true q1538 → Oom.Miss true (Oom.dot
     (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q646 q1565)) → False) (q1566 : Oom.Miss true q1424) (q1567 : Oom.Miss true q1371) (q1568 : Oom.Miss true q1517) (q1569 : Oom.Miss true q1536) (q1570 : Oom.Miss true q1537)
     (q1571 : Oom.Miss true q1538) (q1572 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q1376))) => have q1581 := (fun (q1574 : Oom.Holds false q647) =>
     have q1580 := (Oom.fuse_pos _ _ _ _ _ _ q1579 rfl rfl rfl true _ q1572 q1574 :); (q1564 q1566 q1567 q1568 q1569 q1570 q1571 q1580 :) :); (Oom.pivot _ _ (fun (q1573 : Oom.Miss false q647) => q1563 q1573) q1581 :)
   let q1585 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q700 q1565)
   have q1597 := Oom.fuse_right _ _ _ _ _ _ q1503 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1598 := Oom.fuse_left _ _ _ _ _ _ q1597 q646 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1599 := Oom.fuse_cancel _ _ _ _ _ _ q1598 q700 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1600 := Oom.fuse_both _ _ _ _ _ _ q1599 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q1602 := Oom.fuse_right _ _ _ _ _ _ q1479 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1603 := Oom.fuse_cancel _ _ _ _ _ _ q1602 q700 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1604 := Oom.fuse_both _ _ _ _ _ _ q1603 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q1607 := fun (q1584 : Oom.Miss true q1424 → Oom.Miss true q1371 → Oom.Miss true q1517 → Oom.Miss true q1536 → Oom.Miss true q1585 → Oom.Miss true q1537 → Oom.Miss true q1538 → False) (q1586 : Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q700 (Oom.dot (Int.ofNat 1) q646 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q700 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False)
     (q1587 : Oom.Miss true q1424) (q1588 : Oom.Miss true q1371) (q1589 : Oom.Miss true q1517) (q1590 : Oom.Miss true q1536) (q1591 : Oom.Miss true q1537) (q1592 : Oom.Miss true q1538) (q1593 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU
     (Oom.dot (Int.ofNat 1) q646 q1565))) => have q1595 := (fun (q1594 : Oom.Miss true q1585) => q1584 q1587 q1588 q1589 q1590 q1594 q1591 q1592 :); have q1606 := (fun (q1596 : Oom.Holds true q1585) =>
     have q1601 := (Oom.fuse_pos _ _ _ _ _ _ q1600 rfl rfl rfl false _ q1593 q1596 :); have q1605 := (Oom.fuse_pos _ _ _ _ _ _ q1604 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1592 q1596 :);
     (q1586 q1601 q1605 :) :); (Oom.pivot _ _ q1595 q1606 :)
   let q1610 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q725 q1565)
   have q1620 := Oom.fuse_left _ _ _ _ _ _ q1526 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1621 := Oom.fuse_right _ _ _ _ _ _ q1620 q700 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1622 := Oom.fuse_cancel _ _ _ _ _ _ q1621 q725 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1623 := Oom.fuse_both _ _ _ _ _ _ q1622 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1627 := fun (q1608 : Oom.Miss false q726 → False) (q1609 : Oom.Miss true q1424 → Oom.Miss true q1371 → Oom.Miss true q1517 → Oom.Miss true q1536 → Oom.Miss true q1610 → Oom.Miss true q1537 → Oom.Miss true q1538 → False)
     (q1611 : Oom.Miss true q1424) (q1612 : Oom.Miss true q1371) (q1613 : Oom.Miss true q1517) (q1614 : Oom.Miss true q1536) (q1615 : Oom.Miss true q1585) (q1616 : Oom.Miss true q1537) (q1617 : Oom.Miss true q1538) => have q1625 := (fun
     (q1619 : Oom.Holds false q726) => have q1624 := (Oom.fuse_pos _ _ _ _ _ _ q1623 rfl rfl rfl true _ q1615 q1619 :); (q1609 q1611 q1612 q1613 q1614 q1624 q1616 q1617 :) :);
     (Oom.pivot _ _ (fun (q1618 : Oom.Miss false q726) => q1608 q1618) q1625 :)
   have q1639 := Oom.fuse_right _ _ _ _ _ _ q51 q251 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1640 := Oom.fuse_left _ _ _ _ _ _ q1639 q1110 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1641 := Oom.fuse_left _ _ _ _ _ _ q1640 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1642 := Oom.fuse_cancel _ _ _ _ _ _ q1641 q760 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1643 := Oom.fuse_both _ _ _ _ _ _ q1642 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
   have q1647 := fun (q1628 : Oom.Miss false q762 → False) (q1629 : Oom.Miss true q1424 → Oom.Miss true q1371 → Oom.Miss true q1517 → Oom.Miss true q1536 → Oom.Miss true q1610 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
     (Int.ofNat 1) q760 q1565)) → Oom.Miss true q1538 → False) (q1630 : Oom.Miss true q1424) (q1631 : Oom.Miss true q1371) (q1632 : Oom.Miss true q1517) (q1633 : Oom.Miss true q1536) (q1634 : Oom.Miss true q1610)
     (q1635 : Oom.Miss true q1537) (q1636 : Oom.Miss true q1538) => have q1645 := (fun (q1638 : Oom.Holds false q762) => have q1644 := (Oom.fuse_pos _ _ _ _ _ _ q1643 rfl rfl rfl true _ q1635 q1638 :);
     (q1629 q1630 q1631 q1632 q1633 q1634 q1644 q1636 :) :); (Oom.pivot _ _ (fun (q1637 : Oom.Miss false q762) => q1628 q1637) q1645 :)
   let q1649 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q807 q1565)
   have q1661 := Oom.fuse_left _ _ _ _ _ _ q1597 q760 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1662 := Oom.fuse_cancel _ _ _ _ _ _ q1661 q807 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1663 := Oom.fuse_both _ _ _ _ _ _ q1662 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q1667 := fun (q1648 : Oom.Miss true q1424 → Oom.Miss true q1371 → Oom.Miss true q1517 → Oom.Miss true q1536 → Oom.Miss true q1610 → Oom.Miss true q1649 → False) (q1650 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q807 (Oom.dot (Int.ofNat 1) q760 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q807 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q1651 : Oom.Miss true q1424)
     (q1652 : Oom.Miss true q1371) (q1653 : Oom.Miss true q1517) (q1654 : Oom.Miss true q1536) (q1655 : Oom.Miss true q1610) (q1656 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q760 q1565)))
     (q1657 : Oom.Miss true q1538) => have q1659 := (fun (q1658 : Oom.Miss true q1649) => q1648 q1651 q1652 q1653 q1654 q1655 q1658 :); have q1666 := (fun (q1660 : Oom.Holds true q1649) => have q1664 := (Oom.fuse_pos _ _ _ _ _ _ q1663
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1656 q1660 :); (q1650 q1664 (@Oom.fuse_pos _ _ _ _ q1649 q1538 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q1565 _ q1602 q807 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 5))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1657 q1660) :) :); (Oom.pivot _ _ q1659 q1666 :)
   have q1678 := Oom.fuse_right _ _ _ _ _ _ q1620 q807 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1679 := Oom.fuse_cancel _ _ _ _ _ _ q1678 q828 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1680 := Oom.fuse_both _ _ _ _ _ _ q1679 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1684 := fun (q1668 : Oom.Miss false q829 → False) (q1669 : Oom.Miss true q1424 → Oom.Miss true q1371 → Oom.Miss true q1517 → Oom.Miss true q1536 → Oom.Miss true q1610 → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
     (Int.ofNat 1) q828 q1565)) → False) (q1670 : Oom.Miss true q1424) (q1671 : Oom.Miss true q1371) (q1672 : Oom.Miss true q1517) (q1673 : Oom.Miss true q1536) (q1674 : Oom.Miss true q1610) (q1675 : Oom.Miss true q1649) =>
     have q1682 := (fun (q1677 : Oom.Holds false q829) => have q1681 := (Oom.fuse_pos _ _ _ _ _ _ q1680 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1675 q1677 :); (q1669 q1670 q1671 q1672 q1673 q1674 q1681 :) :);
     (Oom.pivot _ _ (fun (q1676 : Oom.Miss false q829) => q1668 q1676) q1682 :)
   let q1686 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q858 q1565)
   have q1697 := Oom.fuse_left _ _ _ _ _ _ q1597 q725 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1698 := Oom.fuse_cancel _ _ _ _ _ _ q1697 q858 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1699 := Oom.fuse_both _ _ _ _ _ _ q1698 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1701 := Oom.fuse_left _ _ _ _ _ _ q1597 q828 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1702 := Oom.fuse_cancel _ _ _ _ _ _ q1701 q858 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1703 := Oom.fuse_both _ _ _ _ _ _ q1702 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1706 := fun (q1685 : Oom.Miss true q1424 → Oom.Miss true q1371 → Oom.Miss true q1517 → Oom.Miss true q1536 → Oom.Miss true q1686 → False) (q1687 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q858
     (Oom.dot (Int.ofNat 1) q725 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q858 (Oom.dot (Int.ofNat 1) q828 Oom.dotZ))) → False) (q1688 : Oom.Miss true q1424) (q1689 : Oom.Miss true q1371)
     (q1690 : Oom.Miss true q1517) (q1691 : Oom.Miss true q1536) (q1692 : Oom.Miss true q1610) (q1693 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q828 q1565))) => have q1695 := (fun
     (q1694 : Oom.Miss true q1686) => q1685 q1688 q1689 q1690 q1691 q1694 :); have q1705 := (fun (q1696 : Oom.Holds true q1686) => have q1700 := (Oom.fuse_pos _ _ _ _ _ _ q1699 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1692 q1696 :); have q1704 := (Oom.fuse_pos _ _ _ _ _ _ q1703 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1693 q1696 :); (q1687 q1700 q1704 :) :); (Oom.pivot _ _ q1695 q1705 :)
   let q1708 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q881 q1111)
   have q1718 := Oom.fuse_left _ _ _ _ _ _ q1503 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1719 := Oom.fuse_left _ _ _ _ _ _ q1718 q858 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1720 := Oom.fuse_cancel _ _ _ _ _ _ q1719 q881 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1721 := Oom.fuse_both _ _ _ _ _ _ q1720 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1724 := Oom.fuse_cancel _ _ _ _ _ _ q1503 q881 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1725 := Oom.fuse_both _ _ _ _ _ _ q1724 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.ofNat 3) rfl
   have q1728 := fun (q1707 : Oom.Miss true q1424 → Oom.Miss true q1371 → Oom.Miss true q1517 → Oom.Miss true q1708 → Oom.Miss true q1536 → False) (q1709 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q881
     (Oom.dot (Int.ofNat 1) q858 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q881 Oom.dotZ)) → False) (q1710 : Oom.Miss true q1424) (q1711 : Oom.Miss true q1371)
     (q1712 : Oom.Miss true q1517) (q1713 : Oom.Miss true q1536) (q1714 : Oom.Miss true q1686) => have q1716 := (fun (q1715 : Oom.Miss true q1708) => q1707 q1710 q1711 q1712 q1715 q1713 :); have q1723 := (Oom.weaken true true (Int.ofNat 3)
     (Int.ofNat 5) q1111 rfl q1711 :); have q1727 := (fun (q1717 : Oom.Holds true q1708) => have q1722 := (Oom.fuse_pos _ _ _ _ _ _ q1721 rfl rfl rfl false _ q1714 q1717 :); have q1726 := (Oom.fuse_pos _ _ _ _ _ _ q1725 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1723 q1717 :); (q1709 q1722 q1726 :) :); (Oom.pivot _ _ q1716 q1727 :)
   let q1730 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q904 q1111)
   have q1740 := Oom.fuse_left _ _ _ _ _ _ q1503 q881 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1741 := Oom.fuse_cancel _ _ _ _ _ _ q1740 q904 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1742 := Oom.fuse_both _ _ _ _ _ _ q1741 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1746 := fun (q1729 : Oom.Miss true q1424 → Oom.Miss true q1371 → Oom.Miss true q1517 → Oom.Miss true q1730 → False) (q1731 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q904 (Oom.dot
     (Int.ofNat 1) q881 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q904 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q1732 : Oom.Miss true q1424) (q1733 : Oom.Miss true q1371)
     (q1734 : Oom.Miss true q1517) (q1735 : Oom.Miss true q1708) (q1736 : Oom.Miss true q1536) => have q1738 := (fun (q1737 : Oom.Miss true q1730) => q1729 q1732 q1733 q1734 q1737 :); have q1745 := (fun (q1739 : Oom.Holds true q1730) =>
     have q1743 := (Oom.fuse_pos _ _ _ _ _ _ q1742 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1735 q1739 :); (q1731 q1743 (@Oom.fuse_pos _ _ _ _ q1730 q1536 (@Oom.fuse_both _ _ _ _ _ q1372
     (@Oom.fuse_cancel _ _ _ _ q1111 q1372 q1479 q904 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1736 q1739) :) :); (Oom.pivot _ _ q1738 q1745 :)
   let q1748 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q923 q1111)
   have q1757 := Oom.fuse_left _ _ _ _ _ _ q1503 q576 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1758 := Oom.fuse_cancel _ _ _ _ _ _ q1757 q923 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1759 := Oom.fuse_both _ _ _ _ _ _ q1758 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1761 := Oom.fuse_left _ _ _ _ _ _ q1503 q904 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1762 := Oom.fuse_cancel _ _ _ _ _ _ q1761 q923 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1763 := Oom.fuse_both _ _ _ _ _ _ q1762 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1766 := fun (q1747 : Oom.Miss true q1424 → Oom.Miss true q1748 → Oom.Miss true q1371 → False) (q1749 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q923 (Oom.dot
     (Int.ofNat 1) q576 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q923 (Oom.dot (Int.ofNat 1) q904 Oom.dotZ))) → False) (q1750 : Oom.Miss true q1424) (q1751 : Oom.Miss true q1371)
     (q1752 : Oom.Miss true q1517) (q1753 : Oom.Miss true q1730) => have q1755 := (fun (q1754 : Oom.Miss true q1748) => q1747 q1750 q1754 q1751 :); have q1765 := (fun (q1756 : Oom.Holds true q1748) =>
     have q1760 := (Oom.fuse_pos _ _ _ _ _ _ q1759 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1752 q1756 :); have q1764 := (Oom.fuse_pos _ _ _ _ _ _ q1763 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1753 q1756 :); (q1749 q1760 q1764 :) :); (Oom.pivot _ _ q1755 q1765 :)
   let q1769 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q944 q1111)
   have q1775 := Oom.fuse_right _ _ _ _ _ _ q1526 q923 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1776 := Oom.fuse_cancel _ _ _ _ _ _ q1775 q944 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1777 := Oom.fuse_both _ _ _ _ _ _ q1776 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1781 := fun (q1767 : Oom.Miss false q945 → False) (q1768 : Oom.Miss true q1424 → Oom.Miss true q1769 → Oom.Miss true q1371 → False) (q1770 : Oom.Miss true q1424) (q1771 : Oom.Miss true q1748) (q1772 : Oom.Miss true q1371) =>
     have q1779 := (fun (q1774 : Oom.Holds false q945) => have q1778 := (Oom.fuse_pos _ _ _ _ _ _ q1777 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1771 q1774 :); (q1768 q1770 q1778 q1772 :) :);
     (Oom.pivot _ _ (fun (q1773 : Oom.Miss false q945) => q1767 q1773) q1779 :)
   have q1792 := fun (q1782 : Oom.Miss false (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (4 * width SignType)) Oom.dotZ)) → False) (q1783 : Oom.Miss true q1424 → Oom.Miss true q1769 → Oom.Miss true (Oom.dot
     (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (4 * width SignType)) q1111)) → False) (q1784 : Oom.Miss true q1424) (q1785 : Oom.Miss true q1769) (q1786 : Oom.Miss true q1371) => have q1788 := (fun (q1787 : Oom.Miss false
     (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (4 * width SignType)) Oom.dotZ))) => q1782 q1787 :); have q1791 := (fun (q1789 : Oom.Holds false (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
     (4 * width SignType)) Oom.dotZ))) => q1783 q1784 q1785 (@Oom.fuse_pos _ _ _ _ _ q1371 (@Oom.fuse_both _ _ _ _ _ q1111 (@Oom.fuse_cancel _ _ _ q1111 _ q1111 q1526 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 5)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1786 q1789) :); (Oom.pivot _ _ q1788 q1791 :)
   let q1794 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1003 q1111)
   have q1802 := Oom.fuse_left _ _ _ _ _ _ q1503 q944 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1803 := Oom.fuse_cancel _ _ _ _ _ _ q1802 q1003 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1804 := Oom.fuse_both _ _ _ _ _ _ q1803 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1806 := Oom.fuse_left _ _ _ _ _ _ q1503 (Oom.L (4 * width SignType)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1807 := Oom.fuse_cancel _ _ _ _ _ _ q1806 q1003 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1808 := Oom.fuse_both _ _ _ _ _ _ q1807 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1811 := fun (q1793 : Oom.Miss true q1424 → Oom.Miss true q1794 → False) (q1795 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1003 (Oom.dot (Int.ofNat 1) q944 Oom.dotZ))) → Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1003 (Oom.dot (Int.ofNat 1) (Oom.L (4 * width SignType)) Oom.dotZ))) → False) (q1796 : Oom.Miss true q1424) (q1797 : Oom.Miss true q1769) (q1798 : Oom.Miss true (Oom.dot
     (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (4 * width SignType)) q1111))) => have q1800 := (fun (q1799 : Oom.Miss true q1794) => q1793 q1796 q1799 :); have q1810 := (fun (q1801 : Oom.Holds true q1794) =>
     have q1805 := (Oom.fuse_pos _ _ _ _ _ _ q1804 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1797 q1801 :); have q1809 := (Oom.fuse_pos _ _ _ _ _ _ q1808 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1798 q1801 :); (q1795 q1805 q1809 :) :); (Oom.pivot _ _ q1800 q1810 :)
   have q1819 := Oom.fuse_right _ _ _ _ _ _ q1526 q1003 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1820 := Oom.fuse_cancel _ _ _ _ _ _ q1819 q1023 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1821 := Oom.fuse_both _ _ _ _ _ _ q1820 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1824 := fun (q1812 : Oom.Miss false q1024 → False) (q1813 : Oom.Miss true q1424 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1023 q1111)) → False) (q1814 : Oom.Miss true q1424)
     (q1815 : Oom.Miss true q1794) => have q1817 := (fun (q1816 : Oom.Miss false q1024) => q1812 q1816 :); have q1823 := (fun (q1818 : Oom.Holds false q1024) => have q1822 := (Oom.fuse_pos _ _ _ _ _ _ q1821 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1815 q1818 :); (q1813 q1814 q1822 :) :); (Oom.pivot _ _ q1817 q1823 :)
   have q1831 := Oom.fuse_left _ _ _ _ _ _ q1503 q312 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1832 := Oom.fuse_cancel _ _ _ _ _ _ q1831 q1091 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1833 := Oom.fuse_both _ _ _ _ _ _ q1832 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1835 := Oom.fuse_left _ _ _ _ _ _ q1503 q1023 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1836 := Oom.fuse_cancel _ _ _ _ _ _ q1835 q1091 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1837 := Oom.fuse_both _ _ _ _ _ _ q1836 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1841 := fun (q1825 : Oom.Miss true q1112 → False) (q1826 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1091 (Oom.dot (Int.ofNat 1) q312 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1091 (Oom.dot (Int.ofNat 1) q1023 Oom.dotZ))) → False) (q1827 : Oom.Miss true q1424) (q1828 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1023 q1111))) => have q1839 := (fun
     (q1830 : Oom.Holds true q1112) => have q1834 := (Oom.fuse_pos _ _ _ _ _ _ q1833 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1827 q1830 :); have q1838 := (Oom.fuse_pos _ _ _ _ _ _ q1837 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1828 q1830 :); (q1826 q1834 q1838 :) :); (Oom.pivot _ _ (fun (q1829 : Oom.Miss true q1112) => q1825 q1829) q1839 :)
   let q1859 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q87 q41)
   have q1868 := Oom.fuse_right _ _ _ _ _ _ q51 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1869 := Oom.fuse_cancel _ _ _ _ _ _ q1868 q87 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1870 := Oom.fuse_both _ _ _ _ _ _ q1869 Oom.dotU (Int.negSucc 1000123) (Int.ofNat 0) (Int.negSucc 1000123) rfl
   have q1872 := Oom.fuse_right _ _ _ _ _ _ q52 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1873 := Oom.fuse_cancel _ _ _ _ _ _ q1872 q87 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1874 := Oom.fuse_both _ _ _ _ _ _ q1873 Oom.dotU (Int.negSucc 1000122) (Int.ofNat 0) (Int.negSucc 1000122) (@Eq.refl ℤ (Int.negSucc 1000122))
   have q1876 := Oom.fuse_cancel _ _ _ _ _ _ q47 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1877 := Oom.fuse_cancel _ _ _ _ _ _ q1876 q87 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1878 := Oom.fuse_both _ _ _ _ _ _ q1877 Oom.dotU (Int.negSucc 1000122) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1880 := Oom.fuse_cancel _ _ _ _ _ _ q52 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1881 := Oom.fuse_cancel _ _ _ _ _ _ q1880 q87 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1882 := Oom.fuse_both _ _ _ _ _ _ q1881 Oom.dotU (Int.negSucc 1000115) (Int.ofNat 0) (Int.negSucc 1000115) rfl
   have q1884 := Oom.fuse_both _ _ _ _ _ _ q51 q37 (Int.ofNat 2) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1885 := Oom.fuse_cancel _ _ _ _ _ _ q1884 q87 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1886 := Oom.fuse_both _ _ _ _ _ _ q1885 Oom.dotU (Int.negSucc 1000115) (Int.ofNat 0) (Int.negSucc 1000115) rfl
   have q1889 := fun (q1858 : Oom.Miss false q1859 → False) (q1860 : Oom.Miss true (Oom.dot (Int.negSucc 1000123) Oom.dotU q91) → Oom.Miss true q93 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000122) Oom.dotU q94) → Oom.Miss true q96 → Oom.Miss true (Oom.dot (Int.negSucc 1000115) Oom.dotU q97) → False) (q1861 : Oom.Miss true (Oom.dot (Int.negSucc 1000123) Oom.dotU q41)) (q1862 : Oom.Miss true q43)
     (q1863 : Oom.Miss true (Oom.dot (Int.negSucc 1000115) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q1864 : Oom.Miss true q39) => have q1866 := (fun (q1865 : Oom.Miss false q1859) => q1858 q1865 :); have q1888 := (fun
     (q1867 : Oom.Holds false q1859) => have q1871 := (Oom.fuse_pos _ _ _ _ _ _ q1870 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1861 q1867 :); have q1875 := (Oom.fuse_pos _ _ _ _ _ _ q1874 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1862 q1867 :); have q1879 := (Oom.fuse_pos _ _ _ _ _ _ q1878 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1867 :);
     have q1883 := (Oom.fuse_pos _ _ _ _ _ _ q1882 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1863 q1867 :); have q1887 := (Oom.fuse_pos _ _ _ _ _ _ q1886 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1864 q1867 :); (q1860 q1871 q1875 q1879 q1883 q1887 :) :); (Oom.pivot _ _ q1866 q1888 :)
   let q1893 := Oom.dot (Int.negSucc 1000122) Oom.dotU q91
   let q1894 := Oom.dot (Int.negSucc 1) q87 q38
   let q1895 := Oom.dot (Int.negSucc 1) q87 q63
   let q1896 := Oom.dot (Int.negSucc 1) q87 (Oom.dot (Int.ofNat 2) q37 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))
   let q1897 := Oom.dot (Int.negSucc 1000115) Oom.dotU q94
   have q1905 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
   have q1906 := Oom.fuse_both _ _ _ _ _ _ q1905 q37 (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1907 := Oom.fuse_cancel _ _ _ _ _ _ q1906 q87 (Int.negSucc 1) (Int.ofNat 1) rfl
   have q1908 := Oom.fuse_both _ _ _ _ _ _ q1907 Oom.dotU (Int.negSucc 2000239) (Int.ofNat 0) (Int.negSucc 2000239) rfl
   have q1911 := Oom.fuse_left _ _ _ _ _ _ q1905 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1912 := Oom.fuse_both _ _ _ _ _ _ q1911 q37 (Int.ofNat 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1913 := Oom.fuse_cancel _ _ _ _ _ _ q1912 q87 (Int.negSucc 1) (Int.ofNat 1) rfl
   have q1914 := Oom.fuse_both _ _ _ _ _ _ q1913 Oom.dotU (Int.negSucc 2000238) (Int.ofNat 0) (Int.negSucc 2000238) (@Eq.refl ℤ (Int.negSucc 2000238))
   have q1918 := Oom.fuse_cancel _ _ _ _ _ _ q1911 q37 (Int.ofNat 2) (Int.negSucc 0) rfl
   have q1919 := Oom.fuse_cancel _ _ _ _ _ _ q1918 q87 (Int.negSucc 1) (Int.ofNat 1) rfl
   have q1920 := Oom.fuse_both _ _ _ _ _ _ q1919 Oom.dotU (Int.negSucc 2000231) (Int.ofNat 0) (Int.negSucc 2000231) (@Eq.refl ℤ (Int.negSucc 2000231))
   have q1922 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000116)
   have q1923 := Oom.fuse_cancel _ _ _ _ _ _ q1922 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1924 := Oom.fuse_cancel _ _ _ _ _ _ q1923 q87 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1925 := Oom.fuse_both _ _ _ _ _ _ q1924 Oom.dotU (Int.negSucc 1000115) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1928 := Oom.fuse_both _ _ _ _ _ _ q1869 Oom.dotU (Int.negSucc 1000122) (Int.ofNat 0) (Int.negSucc 1000122) rfl
   have q1933 := fun (q1891 : Oom.Miss false q1859 → False) (q1892 : Oom.Miss true q1893 → Oom.Miss true q93 → Oom.Miss true q42 → Oom.Miss true q96 → Oom.Miss true (Oom.dot (Int.negSucc 2000239) Oom.dotU q1894) → Oom.Miss true (Oom.dot
     (Int.negSucc 2000238) Oom.dotU q1895) → Oom.Miss true (Oom.dot (Int.negSucc 2000231) Oom.dotU q1896) → Oom.Miss true q1897 → False) (q1898 : Oom.Miss true q42) (q1899 : Oom.Miss true q43) (q1900 : Oom.Miss true (Oom.dot
     (Int.negSucc 1000115) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q1902 := (fun (q1901 : Oom.Miss false q1859) => q1891 q1901 :); have q1909 := (Oom.weaken true true (Int.negSucc 2000239)
     (Int.negSucc 6) q41 rfl q1898 :); have q1915 := (Oom.weaken true true (Int.negSucc 2000238) (Int.negSucc 1000122) (Oom.dot (Int.negSucc 0) q37 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) rfl q1899 :);
     have q1917 := (Oom.weaken true true (Int.negSucc 2000231) (Int.negSucc 1000115) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q1900 :); have q1927 := (Oom.weaken true true (Int.negSucc 1000122) (Int.negSucc 6) q41 rfl q1898 :);
     have q1932 := (fun (q1903 : Oom.Holds false q1859) => have q1904 := (Oom.fuse_pos _ _ _ _ _ _ q1874 rfl rfl rfl true _ q1899 q1903 :); have q1910 := (Oom.fuse_pos _ _ _ _ _ _ q1908 rfl rfl rfl true _ q1909 q1903 :);
     have q1916 := (Oom.fuse_pos _ _ _ _ _ _ q1914 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1915 q1903 :); have q1921 := (Oom.fuse_pos _ _ _ _ _ _ q1920 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1917 q1903 :); have q1926 := (Oom.fuse_pos _ _ _ _ _ _ q1925 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1903 :); have q1929 := (Oom.fuse_pos _ _ _ _ _ _ q1928 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1927 q1903 :); have q1930 := (Oom.fuse_pos _ _ _ _ _ _ q1882 rfl rfl rfl true _ q1900 q1903 :); (q1892 q1929 q1904 q1898 q1930 q1910 q1916 q1921 q1926 :) :);
     (Oom.pivot _ _ q1902 q1932 :)
   have q1948 := Oom.fuse_left _ _ _ _ _ _ q107 q87 (Int.negSucc 1) (Int.negSucc 1) rfl
   have q1949 := Oom.fuse_cancel _ _ _ _ _ _ q1948 q135 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1950 := Oom.fuse_both _ _ _ _ _ _ q1949 Oom.dotU (Int.negSucc 2000239) (Int.ofNat 0) (Int.negSucc 2000239) rfl
   have q1952 := Oom.fuse_left _ _ _ _ _ _ q112 q87 (Int.negSucc 1) (Int.negSucc 1) rfl
   have q1953 := Oom.fuse_cancel _ _ _ _ _ _ q1952 q135 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1954 := Oom.fuse_both _ _ _ _ _ _ q1953 Oom.dotU (Int.negSucc 2000238) (Int.ofNat 0) (Int.negSucc 2000238) rfl
   have q1956 := Oom.fuse_left _ _ _ _ _ _ q52 q37 (Int.ofNat 2) (Int.ofNat 2) rfl
   have q1957 := Oom.fuse_left _ _ _ _ _ _ q1956 q87 (Int.negSucc 1) (Int.negSucc 1) rfl
   have q1958 := Oom.fuse_cancel _ _ _ _ _ _ q1957 q135 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1959 := Oom.fuse_both _ _ _ _ _ _ q1958 Oom.dotU (Int.negSucc 2000231) (Int.ofNat 0) (Int.negSucc 2000231) rfl
   have q1966 := fun (q1934 : Oom.Miss false q136 → False) (q1935 : Oom.Miss true q139 → Oom.Miss true q140 → Oom.Miss true q42 → Oom.Miss true q142 → Oom.Miss true (Oom.dot (Int.negSucc 2000239) Oom.dotU (Oom.dot
     (Int.negSucc 0) q135 q1894)) → Oom.Miss true (Oom.dot (Int.negSucc 2000238) Oom.dotU (Oom.dot (Int.negSucc 0) q135 q1895)) → Oom.Miss true q1893 → Oom.Miss true (Oom.dot (Int.negSucc 2000231) Oom.dotU (Oom.dot
     (Int.negSucc 0) q135 q1896)) → Oom.Miss true q1897 → False) (q1936 : Oom.Miss true q1893) (q1937 : Oom.Miss true q93) (q1938 : Oom.Miss true q42) (q1939 : Oom.Miss true q96) (q1940 : Oom.Miss true (Oom.dot
     (Int.negSucc 2000239) Oom.dotU q1894)) (q1941 : Oom.Miss true (Oom.dot (Int.negSucc 2000238) Oom.dotU q1895)) (q1942 : Oom.Miss true (Oom.dot (Int.negSucc 2000231) Oom.dotU q1896)) (q1943 : Oom.Miss true q1897) =>
     have q1961 := (Oom.weaken true true (Int.negSucc 1000123) (Int.negSucc 1000122) q91 rfl q1936 :); have q1964 := (fun (q1945 : Oom.Holds false q136) => have q1946 := (Oom.fuse_pos _ _ _ _ _ _ q156 rfl rfl rfl true _ q1937 q1945 :);
     have q1947 := (Oom.fuse_pos _ _ _ _ _ _ q164 rfl rfl rfl true _ q1939 q1945 :); have q1951 := (Oom.fuse_pos _ _ _ _ _ _ q1950 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1940 q1945 :);
     have q1955 := (Oom.fuse_pos _ _ _ _ _ _ q1954 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1941 q1945 :); have q1960 := (Oom.fuse_pos _ _ _ _ _ _ q1959 rfl rfl rfl true _ q1942 q1945 :);
     have q1962 := (Oom.fuse_pos _ _ _ _ _ _ q152 rfl rfl rfl true _ q1961 q1945 :); (q1935 q1962 q1946 q1938 q1947 q1951 q1955 q1936 q1960 q1943 :) :); (Oom.pivot _ _ (fun (q1944 : Oom.Miss false q136) => q1934 q1944) q1964 :)
   have q1979 := Oom.fuse_cancel _ _ _ _ _ _ q522 q87 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1980 := Oom.fuse_cancel _ _ _ _ _ _ q1979 q135 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1981 := Oom.fuse_cancel _ _ _ _ _ _ q1980 q180 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1982 := Oom.fuse_both _ _ _ _ _ _ q1981 Oom.dotU (Int.negSucc 1000122) (Int.negSucc 1000115) (Int.negSucc 6) rfl
   have q1986 := Oom.fuse_both _ _ _ _ _ _ q191 q87 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
   have q1987 := Oom.fuse_right _ _ _ _ _ _ q1986 q135 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1988 := Oom.fuse_cancel _ _ _ _ _ _ q1987 q180 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1989 := Oom.fuse_both _ _ _ _ _ _ q1988 Oom.dotU (Int.negSucc 1000123) (Int.negSucc 1000115) (Int.negSucc 2000239) (@Eq.refl ℤ (Int.negSucc 2000239))
   have q1991 := Oom.fuse_both _ _ _ _ _ _ q498 q87 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
   have q1992 := Oom.fuse_right _ _ _ _ _ _ q1991 q135 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1993 := Oom.fuse_cancel _ _ _ _ _ _ q1992 q180 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1994 := Oom.fuse_both _ _ _ _ _ _ q1993 Oom.dotU (Int.negSucc 1000122) (Int.negSucc 1000115) (Int.negSucc 2000238) (@Eq.refl ℤ (Int.negSucc 2000238))
   have q1996 := Oom.fuse_both _ _ _ _ _ _ q52 q37 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q1997 := Oom.fuse_both _ _ _ _ _ _ q1996 q87 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
   have q1998 := Oom.fuse_right _ _ _ _ _ _ q1997 q135 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1999 := Oom.fuse_cancel _ _ _ _ _ _ q1998 q180 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2000 := Oom.fuse_both _ _ _ _ _ _ q1999 Oom.dotU (Int.negSucc 1000115) (Int.negSucc 1000115) (Int.negSucc 2000231) rfl
   have q2003 := fun (q1967 : Oom.Miss true q139 → Oom.Miss true q140 → Oom.Miss true (Oom.dot (Int.negSucc 1000122) Oom.dotU (Oom.dot (Int.ofNat 1) q180 q138)) → Oom.Miss true q142 → Oom.Miss true q183 → False) (q1968 : Oom.Miss true
     (Oom.dot (Int.negSucc 1000123) Oom.dotU (Oom.dot (Int.negSucc 0) q180 q91)) → Oom.Miss true (Oom.dot (Int.negSucc 1000122) Oom.dotU (Oom.dot (Int.negSucc 0) q180 q92)) → Oom.Miss true q1893 → Oom.Miss true (Oom.dot
     (Int.negSucc 1000115) Oom.dotU (Oom.dot (Int.negSucc 0) q180 q95)) → Oom.Miss true q1897 → False) (q1969 : Oom.Miss true q139) (q1970 : Oom.Miss true q140) (q1971 : Oom.Miss true q42) (q1972 : Oom.Miss true q142) (q1973 : Oom.Miss true
     (Oom.dot (Int.negSucc 2000239) Oom.dotU (Oom.dot (Int.negSucc 0) q135 q1894))) (q1974 : Oom.Miss true (Oom.dot (Int.negSucc 2000238) Oom.dotU (Oom.dot (Int.negSucc 0) q135 q1895))) (q1975 : Oom.Miss true q1893) (q1976 : Oom.Miss true
     (Oom.dot (Int.negSucc 2000231) Oom.dotU (Oom.dot (Int.negSucc 0) q135 q1896))) (q1977 : Oom.Miss true q1897) => have q1984 := (fun (q1978 : Oom.Miss true q183) =>
     have q1983 := (Oom.fuse_neg _ _ _ _ _ _ q1982 rfl rfl rfl true _ q1971 q1978 :); (q1967 q1969 q1970 q1983 q1972 q1978 :) :); have q2002 := (fun (q1985 : Oom.Holds true q183) =>
     have q1990 := (Oom.fuse_pos _ _ _ _ _ _ q1989 rfl rfl rfl true _ q1973 q1985 :); have q1995 := (Oom.fuse_pos _ _ _ _ _ _ q1994 rfl rfl rfl true _ q1974 q1985 :);
     have q2001 := (Oom.fuse_pos _ _ _ _ _ _ q2000 rfl rfl rfl true _ q1976 q1985 :); (q1968 q1990 q1995 q1975 q2001 q1977 :) :); (Oom.pivot _ _ q1984 q2002 :)
   let q2005 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q208 (Oom.dot (Int.negSucc 0) q180 Oom.dotZ))
   have q2015 := Oom.fuse_right _ _ _ _ _ _ q150 q180 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2016 := Oom.fuse_cancel _ _ _ _ _ _ q2015 q208 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2017 := Oom.fuse_both _ _ _ _ _ _ q2016 Oom.dotU (Int.negSucc 1000123) (Int.ofNat 0) (Int.negSucc 1000123) (@Eq.refl ℤ (Int.negSucc 1000123))
   have q2019 := Oom.fuse_right _ _ _ _ _ _ q154 q180 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2020 := Oom.fuse_cancel _ _ _ _ _ _ q2019 q208 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2021 := Oom.fuse_both _ _ _ _ _ _ q2020 Oom.dotU (Int.negSucc 1000122) (Int.ofNat 0) (Int.negSucc 1000122) (@Eq.refl ℤ (Int.negSucc 1000122))
   have q2023 := Oom.fuse_cancel _ _ _ _ _ _ q150 q180 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2024 := Oom.fuse_cancel _ _ _ _ _ _ q2023 q208 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2025 := Oom.fuse_both _ _ _ _ _ _ q2024 Oom.dotU (Int.negSucc 1000122) (Int.ofNat 0) (Int.negSucc 1000122) (@Eq.refl ℤ (Int.negSucc 1000122))
   have q2027 := Oom.fuse_right _ _ _ _ _ _ q162 q180 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2028 := Oom.fuse_cancel _ _ _ _ _ _ q2027 q208 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2029 := Oom.fuse_both _ _ _ _ _ _ q2028 Oom.dotU (Int.negSucc 1000115) (Int.ofNat 0) (Int.negSucc 1000115) (@Eq.refl ℤ (Int.negSucc 1000115))
   have q2031 := Oom.fuse_cancel _ _ _ _ _ _ q158 q180 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2032 := Oom.fuse_cancel _ _ _ _ _ _ q2031 q208 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2033 := Oom.fuse_both _ _ _ _ _ _ q2032 Oom.dotU (Int.negSucc 1000115) (Int.ofNat 0) (Int.negSucc 1000115) (@Eq.refl ℤ (Int.negSucc 1000115))
   have q2036 := fun (q2004 : Oom.Miss false q2005 → False) (q2006 : Oom.Miss true (Oom.dot (Int.negSucc 1000123) Oom.dotU q211) → Oom.Miss true q213 → Oom.Miss true q215 → Oom.Miss true q216 → Oom.Miss true q217 → False)
     (q2007 : Oom.Miss true (Oom.dot (Int.negSucc 1000123) Oom.dotU (Oom.dot (Int.negSucc 0) q180 q91))) (q2008 : Oom.Miss true (Oom.dot (Int.negSucc 1000122) Oom.dotU (Oom.dot (Int.negSucc 0) q180 q92))) (q2009 : Oom.Miss true q1893)
     (q2010 : Oom.Miss true (Oom.dot (Int.negSucc 1000115) Oom.dotU (Oom.dot (Int.negSucc 0) q180 q95))) (q2011 : Oom.Miss true q1897) => have q2013 := (fun (q2012 : Oom.Miss false q2005) => q2004 q2012 :); have q2035 := (fun
     (q2014 : Oom.Holds false q2005) => have q2018 := (Oom.fuse_pos _ _ _ _ _ _ q2017 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2007 q2014 :); have q2022 := (Oom.fuse_pos _ _ _ _ _ _ q2021 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2008 q2014 :); have q2026 := (Oom.fuse_pos _ _ _ _ _ _ q2025 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2009 q2014 :);
     have q2030 := (Oom.fuse_pos _ _ _ _ _ _ q2029 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2010 q2014 :); have q2034 := (Oom.fuse_pos _ _ _ _ _ _ q2033 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2011 q2014 :); (q2006 q2018 q2022 q2026 q2030 q2034 :) :); (Oom.pivot _ _ q2013 q2035 :)
   have q2040 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
   have q2041 := fun (q1 : Nat.lt q5 q24) => have q1114 := (fun (q1109 : Oom.Miss true q1112) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1110 q1091 _ q1111 rfl) q1109) :);
     have q1243 := (Oom.combine _ _ _ q1108 (Oom.FM.Forward.lift1 _ _ q1114 q1241) q1242 :); have q1245 := (Oom.combine _ _ _ q1021 (Oom.combine _ _ _ q1036 q1089 q1243) q1244 :); have q1246 := (Oom.combine _ _ _ q972
     (Oom.FM.Forward.lift2 _ _ _ q977 q997 q1001) q1245 :); have q1248 := (Oom.combine _ _ _ q942 (Oom.combine _ _ _ q959 q961 q1246) q1247 :); have q1254 := (Oom.combine _ _ _ q902 (Oom.combine _ _ _ q921 q1248 q1249) q1253 :);
     have q1255 := (Oom.combine _ _ _ q879 q1254 (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q15)) :); have q1257 := (Oom.combine _ _ _ q826 (Oom.combine _ _ _ q845 q856 q1255) q1256 :); have q1258 := (Oom.combine _ _ _ q745 q756
     (Oom.combine _ _ _ q780 q805 q1257) :); have q1260 := (Oom.combine _ _ _ q667 q698 (Oom.combine _ _ _ q723 q1258 q1259) :); have q1261 := (Oom.combine _ _ _ q596 q610 (Oom.combine _ _ _ q640 q641 q1260) :);
     have q1267 := (Oom.combine _ _ _ q550 (Oom.combine _ _ _ q574 q1261 q1265) q1266 :); have q1268 := (Oom.combine _ _ _ q332 q484 (Oom.combine _ _ _ q511 q526 q1267) :); have q1842 := (Oom.combine _ _ _ q1824 q1089
     (Oom.combine _ _ _ q1841 q1114 q1242) :); have q1843 := (Oom.combine _ _ _ q1792 (Oom.FM.Forward.lift2 _ _ _ q977 q997 q1001) (Oom.combine _ _ _ q1811 q1842 q1244) :); have q1844 := (Oom.combine _ _ _ q1766
     (Oom.combine _ _ _ q1781 q961 q1843) q1247 :); have q1845 := (Oom.combine _ _ _ q1728 (Oom.combine _ _ _ q1746 q1844 q1249) q1253 :); have q1846 := (Oom.combine _ _ _ q1706 q1845 (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q15)) :);
     have q1847 := (Oom.combine _ _ _ q1667 (Oom.combine _ _ _ q1684 q856 q1846) q1256 :); have q1848 := (Oom.combine _ _ _ q1627 q756 (Oom.combine _ _ _ q1647 q805 q1847) :); have q1849 := (Oom.combine _ _ _ q1583 q698
     (Oom.combine _ _ _ q1607 q1848 q1259) :); have q1850 := (Oom.combine _ _ _ q1533 q610 (Oom.combine _ _ _ q1562 q641 q1849) :); have q1851 := (Oom.combine _ _ _ q1490 (Oom.combine _ _ _ q1514 q1850 q1265) q1266 :);
     have q1852 := (Oom.combine _ _ _ q1442 q484 (Oom.combine _ _ _ q1465 q526 q1851) :); have q1853 := (Oom.combine _ _ _ q1367 (Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ q4)) (Oom.combine _ _ _ q1420 q1421 q1852) :);
     have q1854 := (Oom.combine _ _ _ q310 q1268 (Oom.combine _ _ _ q1313 q1215 q1853) :); have q1855 := (Oom.combine _ _ _ q248 (And.left (@Oom.Laws.L_add_lo _ q10 q207 rfl)) q1854 :); have q1856 := (Oom.combine _ _ _ q205
     (Oom.Laws.L_leRow _ _ (Oom.C.self (Nat.card I))) q1855 :); have q1857 := (Oom.combine _ _ _ q124 q133 (Oom.combine _ _ _ q173 q178 q1856) :); have q1890 := (Oom.combine _ _ _ q1889 (And.right q125)
     (Oom.combine _ _ _ q173 q178 q1856) :); have q2037 := (Oom.combine _ _ _ q2036 (And.right (@Oom.Laws.L_add_lo _ q10 q207 rfl)) q1854 :); have q2038 := (Oom.combine _ _ _ q1966 q178 (Oom.combine _ _ _ q2003 q1855 q2037) :);
     have q2039 := (Oom.combine _ _ _ q60 (Oom.combine _ _ _ q85 q1857 q1890) (Oom.combine _ _ _ q1933 (And.right q125) q2038) :); (Oom.combine _ _ _ q35 q2039 q2040 :)
   exact Nat.le_of_not_gt q2041)

end
end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
