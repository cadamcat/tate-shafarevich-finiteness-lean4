-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Sort.Reorder

/-! Batched lookup via sorting and scans. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats

variable {α β ι κ : Type} {n : ℕ}

/-- Forward-fill holes using the last available entry. -/
def fill (x : Fin n → Option α) : Fin n → Option α :=
  let scan := run n none (fun i p => if (x i).isSome then x i else p)
  fun i => scan i.succ

theorem fill_rule {x : Fin n → Option α} {a : α} {j i : Fin n}
    (le : j ≤ i) (anchor : x j = some a)
    (ok : ∀ k, j ≤ k → k ≤ i → (x k).isSome → x k = some a) :
    fill x i = some a := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    simp only [fill, run_succ]
    split
    · exact ok i le le_rfl ‹_›
    · rename_i hn
      have lt : j < i := le.lt_of_ne (by rintro rfl; simp [anchor] at hn)
      let p : Fin n := ⟨i.val - 1, by omega⟩
      have e : p.succ = i.castSucc := by ext; dsimp [p]; omega
      rw [← e]
      have pl : p < i := Fin.lt_def.mpr (by dsimp [p]; omega)
      exact ih p pl (Fin.le_def.mpr (by dsimp [p]; omega))
        (fun k jk kp => ok k jk (kp.trans pl.le))

theorem Gates.fill_wire [Bus α] [Finite (Pin α)] :
    Gates (fill (α := α) (n := n)) (65536 * (1 + width α) * n) := by
  unfold fill
  (suffices q0 : (OfNat.ofNat (nat_lit 0) + ∑ i : Fin n, (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * width
     (Option α)) + tally fun (i : Fin n) => OfNat.ofNat (nat_lit 0)) ≤ OfNat.ofNat (nat_lit 65536) * (OfNat.ofNat (nat_lit 1) + width α) * n from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q1 := @Cost.const (Fin n → Option α) (Option α) instBusOption (Deck.own (Fin n → Option α)) none
      have q6 := fun (q2 : Fin n) => have q3 := (@Cost.weaken _ _ _ (Option α) _ instBusOption _ (fun s => s) (@Cost.own (Fin n → Option α) instBusForall) (fun s => run n none (fun i p => if Option.isSome (s i) = true then s i else p)
        (Fin.castSucc q2)) :); have q4 := (Cost.map (Cost.map (Cost.eval q3 q2) (@isSome α qi1)) true_eq :); (@Cost.itePin _ _ _ _ _ _ _ _ _ _ _ (@instFinitePinOption _ _ qi2) q4 (Cost.eval q3 q2) (@Cost.last _ _ _ _ _) :)
      have q8 := @Cost.last (Fin n → Option α) (Fin (n + 1) → Option α) instBusForall (Deck.own (Fin n → Option α)) (fun s => run n none fun i p => if Option.isSome (s i) = true then s i else p)
      have q9 := @Cost.lam _ _ _ (@Finite.of_fintype (Fin n) (Fin.fintype n)) _ _ _ _ (fun (q7 : Fin n) => Cost.eval q8 (Fin.succ q7))
      exact Cost.le (Cost.bind (Cost.run_wire _ _ q1 q6) q9) q0)); (set_option backward.isDefEq.respectTransparency false in
                                                                    rename_i qi1 qi2
                                                                    let q2 := 1 + width α
                                                                    let q3 := 65536 * q2 * n
                                                                    let q4 := 4 * width (Option α)
                                                                    let q5 := 0 + 0 + 0 + (0 + 0) + q4
                                                                    let q6 := ∑ i : Fin n, q5
                                                                    let q7 := 0 + q6
                                                                    have q8 := @Finite.of_fintype (Fin n) (Fin.fintype n)
                                                                    let q9 := q7 + tally fun (i : Fin n) => OfNat.ofNat (nat_lit 0)
                                                                    let q11 := Oom.dot (Int.ofNat 1) (Oom.L n) Oom.dotZ
                                                                    let q12 := Oom.dot (Int.ofNat 0) Oom.dotU q11
                                                                    let q14 := Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ
                                                                    let q15 := Oom.dot (Int.negSucc 0) Oom.dotU q14
                                                                    have q18 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                                    have q19 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q20 := Oom.fuse_both _ _ _ _ _ _ q19 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q24 := fun (q10 : Oom.Miss false q12 → False) (q13 : Oom.Miss false q15 → False) => have q22 := (fun (q17 : Oom.Holds false q12) =>
                                                                      have q21 := (Oom.fuse_pos _ _ _ _ _ _ q20 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q17 :); (q13 q21 :) :);
                                                                      (Oom.pivot _ _ (fun (q16 : Oom.Miss false q12) => q10 q16) q22 :)
                                                                    let q26 := Oom.L (Nat.card (Fin n))
                                                                    let q27 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q26 q11)
                                                                    have q32 := Oom.fuse_right _ _ _ _ _ _ q18 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q38 := fun (q25 : Oom.Miss false q27 → False) (q28 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q26 Oom.dotZ)) → False)
                                                                      (q29 : Oom.Miss false q12) => have q36 := (fun (q31 : Oom.Holds false q27) => have q35 := (Oom.fuse_pos _ _ _ _ _ _ q34 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                      (@Eq.refl Bool true) false _ q29 q31 :); (q28 q35 :) :); (Oom.pivot _ _ (fun (q30 : Oom.Miss false q27) => q25 q30) q36 :)
                                                                    have q39 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin n))
                                                                    let q41 := peak fun (i : Fin n) => q5
                                                                    let q42 := Nat.card (Fin n) * q41
                                                                    let q43 := Oom.L q42
                                                                    let q44 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 Oom.dotZ)
                                                                    let q46 := Oom.dot (Int.ofNat 1) q43 Oom.dotZ
                                                                    have q53 := fun (q40 : Oom.Miss false q44 → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q26 Oom.dotZ)) → False) (q45 : Oom.Miss false (Oom.dot
                                                                      (Int.ofNat 0) Oom.dotU q46) → False) (q47 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q26 Oom.dotZ))) => have q51 := (fun
                                                                      (q49 : Oom.Holds false q44) => q45 (@Oom.fuse_pos _ _ _ _ q44 _ (@Oom.fuse_both _ _ _ q46 _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q18 q43 _ _ rfl) _ _ _ _ rfl)
                                                                      (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) q49) :);
                                                                      (Oom.pivot _ _ (fun (q48 : Oom.Miss false q44) => q40 q48 q47) q51 :)
                                                                    let q54 := Oom.L q41
                                                                    have q55 := @And.right (Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q43 (Oom.dot 1 q26 (Oom.dot 1 q54 Oom.dotZ)))) → Oom.Miss false (Oom.dot (-1) Oom.dotU (Oom.dot
                                                                      (-1) q43 Oom.dotZ)) → False) ((Oom.Miss false (Oom.dot (-1) Oom.dotU (Oom.dot (-1) q43 Oom.dotZ)) → Oom.Miss false (Oom.dot 0 Oom.dotU
                                                                      (Oom.dot 1 q26 Oom.dotZ)) → False) ∧ (Oom.Miss false (Oom.dot (-1) Oom.dotU (Oom.dot (-1) q43 Oom.dotZ)) → Oom.Miss false (Oom.dot 0 Oom.dotU
                                                                      (Oom.dot 1 q54 Oom.dotZ)) → False)) (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q42))
                                                                    let q57 := Oom.L q9
                                                                    let q58 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q57 q46)
                                                                    have q63 := Oom.fuse_right _ _ _ _ _ _ q18 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 q57 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q69 := fun (q56 : Oom.Miss false q58 → False) (q59 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q57 Oom.dotZ)) → False)
                                                                      (q60 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU q46)) => have q67 := (fun (q62 : Oom.Holds false q58) => have q66 := (Oom.fuse_pos _ _ _ _ _ _ q65
                                                                      (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q60 q62 :); (q59 q66 :) :); (Oom.pivot _ _ (fun (q61 : Oom.Miss false q58) => q56 q61) q67 :)
                                                                    have q70 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
                                                                    have q71 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                                    have q72 := Oom.fuse_right _ _ _ _ _ _ q71 q43 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    let q73 := Oom.L q7
                                                                    have q74 := Oom.fuse_left _ _ _ _ _ _ q72 q73 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 q57 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q77 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q7))
                                                                    have q78 := Oom.fuse_cancel _ _ _ _ _ _ q18 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    let q79 := Oom.L q6
                                                                    have q80 := Oom.fuse_cancel _ _ _ _ _ _ q78 q79 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q82 := @Oom.sum_bound (Fin n) (Fin.fintype n) (fun i => q5)
                                                                    have q83 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q79 q46)) (Oom.Laws.L_leRow _ _ q82)
                                                                    have q84 := Oom.fuse_pos _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q83
                                                                    have q85 := Oom.fuse_left _ _ _ _ _ _ q72 q79 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 q73 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q88 := Oom.fuse_neg _ _ _ _ _ _ q87 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q84
                                                                    have q89 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q91 := Oom.fuse_pos _ _ _ _ _ _ q90 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                                    have q92 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q73 q46))) _ q91
                                                                    have q93 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q73 (Oom.dot (Int.ofNat 1) q79 Oom.dotZ)))) _ _
                                                                      (And.right q77) q88 q92
                                                                    have q94 := Oom.fuse_cancel _ _ _ _ _ _ q78 q73 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q96 := Oom.fuse_pos _ _ _ _ _ _ q95 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q93)
                                                                    have q97 := Oom.fuse_neg _ _ _ _ _ _ q76 rfl rfl rfl false false q96
                                                                    have q98 := @Eq.refl ℕ (@Finset.sum (Fin n) ℕ _ (@Finset.univ (Fin n) (Fintype.ofFinite (Fin n))) (fun i => 0))
                                                                    have q99 := Oom.eq_le (tally fun (i : Fin n) => OfNat.ofNat (nat_lit 0)) _ q98
                                                                    have q100 := @Oom.sum_bound (Fin n) (Fintype.ofFinite (Fin n)) (fun i => 0)
                                                                    let q101 := peak fun (i : Fin n) => OfNat.ofNat (nat_lit 0)
                                                                    have q102 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card (Fin n) * q101))
                                                                    have q104 := Oom.Laws.L_leRow _ _ (peak_le (fun (q103 : Fin n) => Nat.le_refl 0))
                                                                    have q105 := Oom.fuse_left _ _ _ _ _ _ q71 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    let q106 := Oom.L q101
                                                                    have q107 := Oom.fuse_cancel _ _ _ _ _ _ q105 q106 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q109 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                    have q110 := Oom.fuse_pos _ _ _ _ _ _ q109 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                                                    have q111 := Oom.fuse_neg _ _ _ _ _ _ q108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q110
                                                                    have q112 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q106 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ q104 q111
                                                                    have q113 := Oom.fuse_cancel _ _ _ _ _ _ q18 q106 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q115 := Oom.fuse_pos _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                                      (Oom.FM.Forward.toHolds _ _ q112)
                                                                    let q116 := Oom.L (Nat.card (Fin n) * q101)
                                                                    let q117 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q116 Oom.dotZ)
                                                                    have q118 := Oom.FM.Forward.constImp (Oom.Miss false q117) _ q115
                                                                    have q119 := Oom.FM.Forward.lift2 (Oom.Miss false q117) _ _ (And.right (And.right q102)) (@Oom.FM.Forward.trivialImp _) q118
                                                                    have q120 := Oom.fuse_cancel _ _ _ _ _ _ q18 q116 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q121 := Oom.fuse_both _ _ _ _ _ _ q120 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q122 := Oom.fuse_pos _ _ _ _ _ _ q121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q119)
                                                                    have q123 := Oom.fuse_left _ _ _ _ _ _ q71 q116 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    let q124 := @Oom.L (@Finset.sum (Fin n) ℕ _ (@Finset.univ (Fin n) (Fintype.ofFinite (Fin n))) (fun i => 0))
                                                                    have q125 := Oom.fuse_cancel _ _ _ _ _ _ q123 q124 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q126 := Oom.fuse_both _ _ _ _ _ _ q125 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q127 := Oom.fuse_neg _ _ _ _ _ _ q126 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q122
                                                                    have q128 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q124 (Oom.dot (Int.ofNat 1) q116 Oom.dotZ)))) _
                                                                      (Oom.Laws.L_leRow _ _ q100) q127
                                                                    have q129 := Oom.fuse_cancel _ _ _ _ _ _ q18 q124 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                    have q131 := Oom.fuse_pos _ _ _ _ _ _ q130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q128)
                                                                    have q132 := Oom.fuse_left _ _ _ _ _ _ q71 q124 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    let q133 := Oom.L (tally fun (i : Fin n) => OfNat.ofNat (nat_lit 0))
                                                                    have q134 := Oom.fuse_cancel _ _ _ _ _ _ q132 q133 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q136 := Oom.fuse_neg _ _ _ _ _ _ q135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q131
                                                                    have q137 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q133 (Oom.dot (Int.ofNat 1) q124 Oom.dotZ)))) _
                                                                      (Oom.Laws.L_leRow _ _ q99) q136
                                                                    have q138 := Oom.fuse_cancel _ _ _ _ _ _ q18 q133 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q140 := Oom.fuse_pos _ _ _ _ _ _ q139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                                      (Oom.FM.Forward.toHolds _ _ q137)
                                                                    have q141 := Oom.FM.Forward.constImp (Oom.Miss false q58) _ q140
                                                                    have q142 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q57 (Oom.dot (Int.ofNat 1) q73 Oom.dotZ)))) _ _
                                                                      (And.left q70) q97 q141
                                                                    have q151 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 13)
                                                                    have q152 := Oom.fuse_cancel _ _ _ _ _ _ q151 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q153 := Oom.fuse_both _ _ _ _ _ _ q152 Oom.dotU (Int.ofNat 0) (Int.negSucc 12) (Int.negSucc 0) rfl
                                                                    have q156 := fun (q145 : Oom.Miss false q15 → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q146 : Oom.Miss false
                                                                      (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False) (q147 : Oom.Miss false q15) => have q149 := (fun (q148 : Oom.Miss true (Oom.dot
                                                                      (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q145 q147 q148 :); have q155 := (fun (q150 : Oom.Holds true (Oom.dot (Int.negSucc 12) Oom.dotU
                                                                      (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q154 := (Oom.fuse_pos _ _ _ _ _ _ q153 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q150 :);
                                                                      (q146 q154 :) :); (Oom.pivot _ _ q149 q155 :)
                                                                    let q158 := Oom.L (width α)
                                                                    let q159 := Oom.dot (Int.ofNat 1) q158 Oom.dotZ
                                                                    let q160 := Oom.dot (Int.negSucc 12) Oom.dotU q159
                                                                    let q162 := Oom.dot (Int.negSucc 0) q158 Oom.dotZ
                                                                    let q163 := Oom.dot (Int.negSucc 0) Oom.dotU q162
                                                                    let q164 := Oom.dot (Int.negSucc 0) q158 q14
                                                                    let q165 := Oom.dot (Int.negSucc 0) q158 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                                                                    have q171 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 14)
                                                                    have q172 := Oom.fuse_cancel _ _ _ _ _ _ q171 q158 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.negSucc 0) (Int.negSucc 12) (Int.negSucc 0) rfl
                                                                    have q175 := Oom.fuse_left _ _ _ _ _ _ q18 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q176 := Oom.fuse_cancel _ _ _ _ _ _ q175 q158 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.negSucc 16) (Int.negSucc 12) (Int.negSucc 29) rfl
                                                                    have q180 := Oom.fuse_left _ _ _ _ _ _ q18 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 q158 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.negSucc 12) (Int.negSucc 12) (Int.negSucc 25) rfl
                                                                    have q186 := fun (q157 : Oom.Miss false q15 → Oom.Miss true q160 → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False)
                                                                      (q161 : Oom.Miss false q163 → Oom.Miss false q15 → Oom.Miss true (Oom.dot (Int.negSucc 16) Oom.dotU q164) → Oom.Miss true (Oom.dot
                                                                      (Int.negSucc 12) Oom.dotU q165) → False) (q166 : Oom.Miss false q15) (q167 : Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1)
                                                                      (Oom.L 1) Oom.dotZ))) => have q169 := (fun (q168 : Oom.Miss true q160) => q157 q166 q168 q167 :); have q178 := (Oom.weaken true false (Int.negSucc 29)
                                                                      (Int.negSucc 0) q14 rfl q166 :); have q183 := (Oom.weaken true true (Int.negSucc 25) (Int.negSucc 12) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q167 :);
                                                                      have q185 := (fun (q170 : Oom.Holds true q160) => have q174 := (Oom.fuse_pos _ _ _ _ _ _ q173 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q170 :);
                                                                      have q179 := (Oom.fuse_pos _ _ _ _ _ _ q177 rfl rfl rfl true _ q178 q170 :); have q184 := (Oom.fuse_pos _ _ _ _ _ _ q182 rfl rfl rfl true _ q183 q170 :);
                                                                      (q161 q174 q166 q179 q184 :) :); (Oom.pivot _ _ q169 q185 :)
                                                                    let q188 := Oom.L (65536 * q2)
                                                                    let q189 := Oom.dot (Int.negSucc 15) Oom.dotU (Oom.dot (Int.ofNat 1) q188 Oom.dotZ)
                                                                    let q191 := Oom.dot (Int.negSucc 0) q188 Oom.dotZ
                                                                    let q192 := Oom.dot (Int.negSucc 0) q188 q14
                                                                    have q198 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 17)
                                                                    have q199 := Oom.fuse_cancel _ _ _ _ _ _ q198 q188 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q200 := Oom.fuse_both _ _ _ _ _ _ q199 Oom.dotU (Int.negSucc 0) (Int.negSucc 15) (Int.negSucc 0) rfl
                                                                    have q202 := Oom.fuse_left _ _ _ _ _ _ q18 q158 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 q188 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.ofNat 3) (Int.negSucc 15) (Int.negSucc 12) rfl
                                                                    have q207 := Oom.fuse_cancel _ _ _ _ _ _ q175 q188 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.negSucc 0) (Int.negSucc 15) (Int.negSucc 16) rfl
                                                                    have q210 := Oom.fuse_cancel _ _ _ _ _ _ q180 q188 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q211 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.ofNat 3) (Int.negSucc 15) (Int.negSucc 12) rfl
                                                                    have q215 := fun (q187 : Oom.Miss false q189 → False) (q190 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q191) → Oom.Miss false q15 → Oom.Miss true (Oom.dot
                                                                      (Int.negSucc 0) Oom.dotU q192) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q188 q159)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU
                                                                      (Oom.dot (Int.negSucc 0) q188 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q193 : Oom.Miss false q15) (q194 : Oom.Miss true q160) (q195 : Oom.Miss true (Oom.dot
                                                                      (Int.negSucc 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q206 := (Oom.weaken true false (Int.negSucc 16) (Int.negSucc 0) q14 rfl q193 :);
                                                                      have q213 := (fun (q197 : Oom.Holds false q189) => have q201 := (Oom.fuse_pos _ _ _ _ _ _ q200 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _
                                                                      (Oom.miss_neg false (Int.negSucc 0) rfl) q197 :); have q205 := (Oom.fuse_pos _ _ _ _ _ _ q204 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                      (@Eq.refl Bool true) true _ q194 q197 :); have q209 := (Oom.fuse_pos _ _ _ _ _ _ q208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q206 q197 :);
                                                                      have q212 := (Oom.fuse_pos _ _ _ _ _ _ q211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q195 q197 :); (q190 q201 q193 q209 q205 q212 :) :);
                                                                      (Oom.pivot _ _ (fun (q196 : Oom.Miss false q189) => q187 q196) q213 :)
                                                                    let q217 := Oom.L q2
                                                                    let q218 := Oom.dot (Int.negSucc 0) q217 (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ)
                                                                    let q219 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q188 q218)
                                                                    let q222 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q217 Oom.dotZ)
                                                                    have q224 := fun (q216 : Oom.Miss false q219) (q220 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ)))
                                                                      (q221 : Oom.Miss false q222) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q188 _ q218 _
                                                                      (@Oom.Order.step _ _ _ q217 _ _ rfl) rfl) q216) q220 q221
                                                                    have q225 := Oom.fuse_left _ _ _ _ _ _ q71 (Oom.L 65536) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q226 := Oom.fuse_left _ _ _ _ _ _ q225 q217 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q227 := Oom.fuse_cancel _ _ _ _ _ _ q226 q188 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.ofNat 0) (Int.negSucc 15) (Int.ofNat 16) rfl
                                                                    have q229 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                                                                    have q230 := Oom.fuse_left _ _ _ _ _ _ q71 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q231 := Oom.fuse_cancel _ _ _ _ _ _ q230 q217 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q232 := Oom.fuse_both _ _ _ _ _ _ q231 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q233 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q235 := Oom.fuse_pos _ _ _ _ _ _ q234 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
                                                                    have q236 := Oom.fuse_neg _ _ _ _ _ _ q232 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q235
                                                                    have q237 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q217 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q229 q236
                                                                    have q238 := Oom.fuse_left _ _ _ _ _ _ q18 (Oom.L 65536) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q239 := Oom.fuse_cancel _ _ _ _ _ _ q238 q217 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
                                                                    have q241 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.L 65536) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 16) (Int.negSucc 15) (Int.ofNat 0) rfl
                                                                    have q243 := Oom.fuse_pos _ _ _ _ _ _ q242 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 65536 rfl 16 (@Eq.refl Bool true)))
                                                                    have q244 := Oom.fuse_pos _ _ _ _ _ _ q240 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q243 (Oom.FM.Forward.toHolds _ _ q237)
                                                                    have q245 := Oom.fuse_neg _ _ _ _ _ _ q228 rfl rfl rfl false false q244
                                                                    have q246 := Oom.fuse_cancel _ _ _ _ _ _ q198 (Oom.L 65536) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q247 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.negSucc 0) (Int.negSucc 15) (Int.negSucc 0) rfl
                                                                    have q248 := Oom.fuse_pos _ _ _ _ _ _ q247 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 65536 rfl 16
                                                                      (@Eq.refl Bool true)))
                                                                    have q249 := Oom.FM.Forward.constImp (Oom.Miss false q189) _ q248
                                                                    have q250 := Oom.fuse_cancel _ _ _ _ _ _ q18 q217 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q251 := Oom.fuse_both _ _ _ _ _ _ q250 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q252 := Oom.fuse_pos _ _ _ _ _ _ q251 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                                      (Oom.FM.Forward.toHolds _ _ q237)
                                                                    have q253 := Oom.FM.Forward.constImp (Oom.Miss false q189) _ q252
                                                                    let q255 := Oom.L q3
                                                                    let q256 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q255 q192)
                                                                    let q258 := Oom.dot (Int.negSucc 0) q255 Oom.dotZ
                                                                    let q259 := Oom.dot (Int.negSucc 0) Oom.dotU q258
                                                                    have q268 := Oom.fuse_right _ _ _ _ _ _ q18 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q269 := Oom.fuse_right _ _ _ _ _ _ q268 q188 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q270 := Oom.fuse_cancel _ _ _ _ _ _ q269 q255 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q273 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q274 := Oom.fuse_right _ _ _ _ _ _ q273 q188 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q275 := Oom.fuse_cancel _ _ _ _ _ _ q274 q255 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q279 := Oom.fuse_left _ _ _ _ _ _ q273 q158 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q280 := Oom.fuse_right _ _ _ _ _ _ q279 q188 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q281 := Oom.fuse_cancel _ _ _ _ _ _ q280 q255 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                                    have q284 := Oom.fuse_left _ _ _ _ _ _ q273 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q285 := Oom.fuse_right _ _ _ _ _ _ q284 q188 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q286 := Oom.fuse_cancel _ _ _ _ _ _ q285 q255 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                                    have q290 := fun (q254 : Oom.Miss false q256 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q191) → Oom.Miss false q15 → False)
                                                                      (q257 : Oom.Miss true q259 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q255 q11)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
                                                                      (Int.negSucc 0) q255 (Oom.dot (Int.ofNat 1) q158 q11))) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q255 (Oom.dot (Int.ofNat 1)
                                                                      (Oom.L 1) q11))) → False) (q260 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q191)) (q261 : Oom.Miss false q15) (q262 : Oom.Miss true (Oom.dot
                                                                      (Int.negSucc 0) Oom.dotU q192)) (q263 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q188 q159))) (q264 : Oom.Miss true (Oom.dot
                                                                      (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q188 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) => have q266 := (fun (q265 : Oom.Miss false q256) =>
                                                                      q254 q265 q260 q261 :); have q277 := (Oom.weaken true false (Int.negSucc 0) (Int.negSucc 0) q191 rfl q260 :); have q289 := (fun (q267 : Oom.Holds false q256) =>
                                                                      have q272 := (Oom.fuse_pos _ _ _ _ _ _ q271 rfl rfl rfl true _ q262 q267 :); have q278 := (Oom.fuse_pos _ _ _ _ _ _ q276 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                      (@Eq.refl Bool true) true _ q277 q267 :); have q283 := (Oom.fuse_pos _ _ _ _ _ _ q282 rfl rfl rfl true _ q263 q267 :);
                                                                      have q288 := (Oom.fuse_pos _ _ _ _ _ _ q287 rfl rfl rfl true _ q264 q267 :); (q257 q272 q278 q283 q288 :) :); (Oom.pivot _ _ q266 q289 :)
                                                                    let q293 := Oom.dot (Int.ofNat 1) q26 q258
                                                                    let q294 := Oom.dot (Int.negSucc 0) Oom.dotU q293
                                                                    let q295 := Oom.dot (Int.ofNat 1) q26 (Oom.dot (Int.negSucc 0) q255 q159)
                                                                    let q296 := Oom.dot (Int.ofNat 1) q26 (Oom.dot (Int.negSucc 0) q255 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))
                                                                    have q303 := Oom.fuse_left _ _ _ _ _ _ q32 q255 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q304 := Oom.fuse_cancel _ _ _ _ _ _ q303 q26 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q307 := Oom.fuse_left _ _ _ _ _ _ q32 q158 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q308 := Oom.fuse_left _ _ _ _ _ _ q307 q255 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q309 := Oom.fuse_cancel _ _ _ _ _ _ q308 q26 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q310 := Oom.fuse_both _ _ _ _ _ _ q309 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                                    have q312 := Oom.fuse_left _ _ _ _ _ _ q32 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q313 := Oom.fuse_left _ _ _ _ _ _ q312 q255 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q314 := Oom.fuse_cancel _ _ _ _ _ _ q313 q26 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q315 := Oom.fuse_both _ _ _ _ _ _ q314 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                                    have q319 := fun (q291 : Oom.Miss false q27 → False) (q292 : Oom.Miss true q259 → Oom.Miss true q294 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU q295) → Oom.Miss true
                                                                      (Oom.dot (Int.ofNat 3) Oom.dotU q296) → False) (q297 : Oom.Miss true q259) (q298 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q255 q11)))
                                                                      (q299 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q255 (Oom.dot (Int.ofNat 1) q158 q11)))) (q300 : Oom.Miss true (Oom.dot
                                                                      (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q255 (Oom.dot (Int.ofNat 1) (Oom.L 1) q11)))) => have q317 := (fun (q302 : Oom.Holds false q27) =>
                                                                      have q306 := (Oom.fuse_pos _ _ _ _ _ _ q305 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q298 q302 :);
                                                                      have q311 := (Oom.fuse_pos _ _ _ _ _ _ q310 rfl rfl rfl true _ q299 q302 :); have q316 := (Oom.fuse_pos _ _ _ _ _ _ q315 rfl rfl rfl true _ q300 q302 :);
                                                                      (q292 q297 q306 q311 q316 :) :); (Oom.pivot _ _ (fun (q301 : Oom.Miss false q27) => q291 q301) q317 :)
                                                                    have q329 := Oom.fuse_left _ _ _ _ _ _ q202 q255 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q330 := Oom.fuse_left _ _ _ _ _ _ q329 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q331 := Oom.fuse_cancel _ _ _ _ _ _ q330 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
                                                                    have q334 := Oom.fuse_left _ _ _ _ _ _ q180 q255 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q335 := Oom.fuse_left _ _ _ _ _ _ q334 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q336 := Oom.fuse_cancel _ _ _ _ _ _ q335 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q337 := Oom.fuse_both _ _ _ _ _ _ q336 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
                                                                    have q340 := fun (q320 : Oom.Miss false (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ)) → False)
                                                                      (q321 : Oom.Miss true q259 → Oom.Miss true q294 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) q295)) → Oom.Miss true (Oom.dot
                                                                      (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) q296)) → False) (q322 : Oom.Miss true q259) (q323 : Oom.Miss true q294) (q324 : Oom.Miss true (Oom.dot
                                                                      (Int.ofNat 3) Oom.dotU q295)) (q325 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU q296)) => have q327 := (fun (q326 : Oom.Miss false (Oom.dot (Int.ofNat 2) Oom.dotU
                                                                      (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ))) => q320 q326 :); have q339 := (fun (q328 : Oom.Holds false (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                                      (Oom.L 4) Oom.dotZ))) => have q333 := (Oom.fuse_pos _ _ _ _ _ _ q332 rfl rfl rfl true _ q324 q328 :);
                                                                      have q338 := (Oom.fuse_pos _ _ _ _ _ _ q337 rfl rfl rfl true _ q325 q328 :); (q321 q322 q323 q333 q338 :) :); (Oom.pivot _ _ q327 q339 :)
                                                                    have q341 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 4) 2 (@Eq.refl Bool true)
                                                                    let q343 := Oom.L (width α + 1)
                                                                    let q344 := Oom.dot (Int.ofNat 1) (Oom.L 4) q293
                                                                    let q345 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q343 q344)
                                                                    have q354 := Oom.fuse_right _ _ _ _ _ _ q202 q255 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q355 := Oom.fuse_right _ _ _ _ _ _ q354 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q356 := Oom.fuse_right _ _ _ _ _ _ q355 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 q343 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q358 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                                    have q360 := Oom.fuse_right _ _ _ _ _ _ q180 q255 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q361 := Oom.fuse_right _ _ _ _ _ _ q360 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q362 := Oom.fuse_right _ _ _ _ _ _ q361 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 q343 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                                                    have q367 := fun (q342 : Oom.Miss true q259 → Oom.Miss true q345 → Oom.Miss true q294 → False) (q346 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                                      (Int.negSucc 0) q343 q159)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q343 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False)
                                                                      (q347 : Oom.Miss true q259) (q348 : Oom.Miss true q294) (q349 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) q295)))
                                                                      (q350 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) q296))) => have q352 := (fun (q351 : Oom.Miss true q345) => q342 q347 q351 q348 :);
                                                                      have q366 := (fun (q353 : Oom.Holds true q345) => have q359 := (Oom.fuse_pos _ _ _ _ _ _ q358 rfl rfl rfl false _ q349 q353 :);
                                                                      have q365 := (Oom.fuse_pos _ _ _ _ _ _ q364 rfl rfl rfl false _ q350 q353 :); (q346 q359 q365 :) :); (Oom.pivot _ _ q352 q366 :)
                                                                    let q369 := Oom.L (width (Option α))
                                                                    let q370 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q369 (Oom.dot (Int.ofNat 1) q343 Oom.dotZ))
                                                                    have q377 := Oom.fuse_left _ _ _ _ _ _ q18 q255 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q378 := Oom.fuse_left _ _ _ _ _ _ q377 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q379 := Oom.fuse_left _ _ _ _ _ _ q378 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q380 := Oom.fuse_right _ _ _ _ _ _ q379 q343 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q381 := Oom.fuse_cancel _ _ _ _ _ _ q380 q369 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q386 := fun (q368 : Oom.Miss false q370 → False) (q371 : Oom.Miss true q259 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                                      (Int.ofNat 1) q369 q344)) → Oom.Miss true q294 → False) (q372 : Oom.Miss true q259) (q373 : Oom.Miss true q345) (q374 : Oom.Miss true q294) => have q384 := (fun
                                                                      (q376 : Oom.Holds false q370) => have q383 := (Oom.fuse_pos _ _ _ _ _ _ q382 rfl rfl rfl true _ q373 q376 :); (q371 q372 q383 q374 :) :);
                                                                      (Oom.pivot _ _ (fun (q375 : Oom.Miss false q370) => q368 q375) q384 :)
                                                                    have q387 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_option _ _ qi2))
                                                                    let q389 := Oom.L q4
                                                                    let q390 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q389 q293)
                                                                    have q398 := Oom.fuse_right _ _ _ _ _ _ q18 q255 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q399 := Oom.fuse_right _ _ _ _ _ _ q398 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q400 := Oom.fuse_left _ _ _ _ _ _ q399 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q401 := Oom.fuse_left _ _ _ _ _ _ q400 q369 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q402 := Oom.fuse_cancel _ _ _ _ _ _ q401 q389 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q403 := Oom.fuse_both _ _ _ _ _ _ q402 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                                    have q407 := fun (q388 : Oom.Miss true q390 → Oom.Miss true q259 → False) (q391 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q389 (Oom.dot
                                                                      (Int.ofNat 1) q369 (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q389 Oom.dotZ)) → False)
                                                                      (q392 : Oom.Miss true q259) (q393 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q369 q344))) (q394 : Oom.Miss true q294) => have q396 := (fun
                                                                      (q395 : Oom.Miss true q390) => q388 q395 q392 :); have q406 := (fun (q397 : Oom.Holds true q390) =>
                                                                      have q404 := (Oom.fuse_pos _ _ _ _ _ _ q403 rfl rfl rfl false _ q393 q397 :); (q391 q404 (@Oom.fuse_pos _ _ _ _ q390 q294 (@Oom.fuse_both _ _ _ _ _ q293
                                                                      (@Oom.fuse_cancel _ _ _ _ q293 q293 q399 q389 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                      (@Eq.refl Bool true) _ _ q394 q397) :) :); (Oom.pivot _ _ q396 q406 :)
                                                                    let q409 := Oom.dot (Int.ofNat 1) q389 Oom.dotZ
                                                                    let q410 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q54 q409)
                                                                    have q416 := Oom.fuse_right _ _ _ _ _ _ q378 q389 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q417 := Oom.fuse_cancel _ _ _ _ _ _ q416 q54 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q422 := fun (q408 : Oom.Miss false q410 → False) (q411 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q54 q293)) → Oom.Miss true q259 → False)
                                                                      (q412 : Oom.Miss true q390) (q413 : Oom.Miss true q259) => have q420 := (fun (q415 : Oom.Holds false q410) => have q419 := (Oom.fuse_pos _ _ _ _ _ _ q418
                                                                      (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q412 q415 :); (q411 q419 q413 :) :);
                                                                      (Oom.pivot _ _ (fun (q414 : Oom.Miss false q410) => q408 q414) q420 :)
                                                                    have q424 := Oom.Laws.L_leRow _ _ (peak_le (fun (q423 : Fin n) => Nat.le_refl q5))
                                                                    have q425 := Oom.fuse_right _ _ _ _ _ _ q71 q389 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    let q426 := Oom.L q5
                                                                    have q427 := Oom.fuse_left _ _ _ _ _ _ q425 q426 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q428 := Oom.fuse_cancel _ _ _ _ _ _ q427 q54 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q429 := Oom.fuse_both _ _ _ _ _ _ q428 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q430 := And.right (And.right (@Oom.Laws.L_add_up _ q4 q5 rfl))
                                                                    have q431 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0 + (0 + 0)))
                                                                    have q432 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                                                    have q433 := Oom.fuse_cancel _ _ _ _ _ _ q105 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q434 := Oom.fuse_both _ _ _ _ _ _ q433 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q435 := Oom.fuse_neg _ _ _ _ _ _ q434 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q110
                                                                    have q436 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q91
                                                                    have q437 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                                      (And.right q432) q435 q436
                                                                    have q438 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q439 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                                                    have q440 := Oom.fuse_pos _ _ _ _ _ _ q439 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q437)
                                                                    have q441 := Oom.fuse_left _ _ _ _ _ _ q71 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q442 := Oom.fuse_cancel _ _ _ _ _ _ q441 (Oom.L (0 + 0 + 0 + (0 + 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q443 := Oom.fuse_both _ _ _ _ _ _ q442 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q444 := Oom.fuse_neg _ _ _ _ _ _ q443 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q440
                                                                    have q445 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0)))
                                                                    have q446 := Oom.fuse_cancel _ _ _ _ _ _ q105 (Oom.L (0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q447 := Oom.fuse_both _ _ _ _ _ _ q446 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                                    have q448 := Oom.fuse_neg _ _ _ _ _ _ q447 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q110
                                                                    have q449 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q450 := Oom.fuse_pos _ _ _ _ _ _ q449 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                                      (Oom.FM.Forward.toHolds _ _ q437)
                                                                    have q451 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) Oom.dotZ))) _ q450
                                                                    have q452 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) (Oom.dot (Int.ofNat 1)
                                                                      (Oom.L 0) Oom.dotZ)))) _ _ (And.right q445) q448 q451
                                                                    have q453 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q454 := Oom.fuse_both _ _ _ _ _ _ q453 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q455 := Oom.fuse_pos _ _ _ _ _ _ q454 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                                      (Oom.FM.Forward.toHolds _ _ q452)
                                                                    have q456 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0 + (0 + 0))) Oom.dotZ))) _ q455
                                                                    have q457 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0 + (0 + 0))) (Oom.dot (Int.ofNat 1) (Oom.L
                                                                      (0 + 0)) Oom.dotZ)))) _ _ (And.right (And.right q431)) q444 q456
                                                                    have q458 := Oom.fuse_cancel _ _ _ _ _ _ q18 (Oom.L (0 + 0 + 0 + (0 + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q459 := Oom.fuse_both _ _ _ _ _ _ q458 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q460 := Oom.fuse_pos _ _ _ _ _ _ q459 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl)
                                                                      (Oom.FM.Forward.toHolds _ _ q457)
                                                                    let q461 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q426 q409)
                                                                    have q462 := Oom.FM.Forward.constImp (Oom.Miss false q461) _ q460
                                                                    have q463 := Oom.FM.Forward.lift2 (Oom.Miss false q461) _ _ q430 (@Oom.FM.Forward.trivialImp _) q462
                                                                    have q464 := Oom.fuse_cancel _ _ _ _ _ _ q18 q389 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q465 := Oom.fuse_cancel _ _ _ _ _ _ q464 q426 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q467 := Oom.fuse_pos _ _ _ _ _ _ q466 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q463)
                                                                    have q468 := Oom.fuse_neg _ _ _ _ _ _ q429 rfl rfl rfl false false q467
                                                                    have q469 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q54 (Oom.dot (Int.ofNat 1) q426 Oom.dotZ)))) _ q424 q468
                                                                    let q471 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q43 q258)
                                                                    have q477 := Oom.fuse_left _ _ _ _ _ _ q398 q26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q478 := Oom.fuse_left _ _ _ _ _ _ q477 q54 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q479 := Oom.fuse_cancel _ _ _ _ _ _ q478 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q480 := Oom.fuse_both _ _ _ _ _ _ q479 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q482 := Oom.fuse_cancel _ _ _ _ _ _ q398 q43 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q483 := Oom.fuse_both _ _ _ _ _ _ q482 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q487 := fun (q470 : Oom.Miss true q471 → False) (q472 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 (Oom.dot (Int.ofNat 1) q54 (Oom.dot
                                                                      (Int.ofNat 1) q26 Oom.dotZ)))) → Oom.Miss false q44 → False) (q473 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q54 q293)))
                                                                      (q474 : Oom.Miss true q259) => have q485 := (fun (q476 : Oom.Holds true q471) => have q481 := (Oom.fuse_pos _ _ _ _ _ _ q480 rfl rfl rfl false _ q473 q476 :);
                                                                      have q484 := (Oom.fuse_pos _ _ _ _ _ _ q483 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q474 q476 :); (q472 q481 q484 :) :);
                                                                      (Oom.pivot _ _ (fun (q475 : Oom.Miss true q471) => q470 q475) q485 :)
                                                                    have q493 := Oom.fuse_right _ _ _ _ _ _ q377 q43 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                                    have q494 := Oom.fuse_cancel _ _ _ _ _ _ q493 q57 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q495 := Oom.fuse_both _ _ _ _ _ _ q494 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q499 := fun (q488 : Oom.Miss false q58 → False) (q489 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q57 q258)) → False)
                                                                      (q490 : Oom.Miss true q471) => have q497 := (fun (q492 : Oom.Holds false q58) => have q496 := (Oom.fuse_pos _ _ _ _ _ _ q495 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                      (@Eq.refl Bool true) true _ q490 q492 :); (q489 q496 :) :); (Oom.pivot _ _ (fun (q491 : Oom.Miss false q58) => q488 q491) q497 :)
                                                                    have q506 := fun (q503 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q43 (Oom.dot (Int.ofNat 1) q54 (Oom.dot (Int.ofNat 1) q26 Oom.dotZ)))))
                                                                      (q504 : Oom.Miss false q44) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q42)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q43 _ _ _
                                                                      (@Oom.Order.step _ _ q26 q54 _ _ rfl) rfl) q503) q504
                                                                    have q511 := fun (q508 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q389 (Oom.dot (Int.ofNat 1) q369 (Oom.dot (Int.ofNat 1)
                                                                      (Oom.L 4) Oom.dotZ))))) (q509 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q389 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _
                                                                      (@Eq.refl ℕ q4)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q389 _ _ _ (@Oom.Order.step _ _ _ q369 _ _ rfl) rfl) q508) q509
                                                                    have q513 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (width α + 1))
                                                                    have q528 := Oom.fuse_left _ _ _ _ _ _ q18 q158 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q529 := Oom.fuse_cancel _ _ _ _ _ _ q528 (Oom.L 65536) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q530 := Oom.fuse_both _ _ _ _ _ _ q529 Oom.dotU (Int.negSucc 0) (Int.negSucc 15) (Int.negSucc 16) rfl
                                                                    have q532 := Oom.fuse_left _ _ _ _ _ _ q175 q158 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q533 := Oom.fuse_cancel _ _ _ _ _ _ q532 (Oom.L 65536) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q534 := Oom.fuse_both _ _ _ _ _ _ q533 Oom.dotU (Int.negSucc 0) (Int.negSucc 15) (Int.negSucc 16) rfl
                                                                    have q536 := Oom.fuse_left _ _ _ _ _ _ q180 q158 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q537 := Oom.fuse_cancel _ _ _ _ _ _ q536 (Oom.L 65536) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q538 := Oom.fuse_both _ _ _ _ _ _ q537 Oom.dotU (Int.ofNat 3) (Int.negSucc 15) (Int.negSucc 12) rfl
                                                                    have q542 := fun (q518 : Oom.Miss false (Oom.dot (Int.negSucc 15) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) Oom.dotZ)) → False) (q519 : Oom.Miss true (Oom.dot
                                                                      (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ)) → Oom.Miss false q163 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                                      (Oom.L 65536) q162)) → Oom.Miss false q15 → Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) q164)) → Oom.Miss true (Oom.dot
                                                                      (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) q165)) → False) (q520 : Oom.Miss false q163) (q521 : Oom.Miss false q15) (q522 : Oom.Miss true (Oom.dot
                                                                      (Int.negSucc 16) Oom.dotU q164)) (q523 : Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q165)) => have q525 := (fun (q524 : Oom.Miss false (Oom.dot
                                                                      (Int.negSucc 15) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) Oom.dotZ))) => q518 q524 :); have q527 := (Oom.weaken false false (Int.negSucc 16)
                                                                      (Int.negSucc 0) q162 rfl q520 :); have q541 := (fun (q526 : Oom.Holds false (Oom.dot (Int.negSucc 15) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) Oom.dotZ))) =>
                                                                      have q531 := (Oom.fuse_pos _ _ _ _ _ _ q530 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q527 q526 :);
                                                                      have q535 := (Oom.fuse_pos _ _ _ _ _ _ q534 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q522 q526 :);
                                                                      have q539 := (Oom.fuse_pos _ _ _ _ _ _ q538 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q523 q526 :); (q519 (@Oom.fuse_pos _ _ _ _ _ _
                                                                      (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q151 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                      (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q526) q520 q531 q521 q535 q539 :) :); (Oom.pivot _ _ q525 q541 :)
                                                                    have q543 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 65536) 16 (@Eq.refl Bool true)
                                                                    let q545 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q217 q162)
                                                                    have q556 := Oom.fuse_right _ _ _ _ _ _ q18 q158 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q557 := Oom.fuse_cancel _ _ _ _ _ _ q556 q217 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q558 := Oom.fuse_both _ _ _ _ _ _ q557 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q560 := Oom.fuse_left _ _ _ _ _ _ q556 (Oom.L 65536) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q561 := Oom.fuse_cancel _ _ _ _ _ _ q560 q217 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q562 := Oom.fuse_both _ _ _ _ _ _ q561 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q564 := Oom.fuse_right _ _ _ _ _ _ q175 q158 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q565 := Oom.fuse_left _ _ _ _ _ _ q564 (Oom.L 65536) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q566 := Oom.fuse_cancel _ _ _ _ _ _ q565 q217 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q567 := Oom.fuse_both _ _ _ _ _ _ q566 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q569 := Oom.fuse_cancel _ _ _ _ _ _ q18 q158 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                                    have q570 := Oom.fuse_left _ _ _ _ _ _ q569 (Oom.L 65536) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q571 := Oom.fuse_cancel _ _ _ _ _ _ q570 q217 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q572 := Oom.fuse_both _ _ _ _ _ _ q571 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                                    have q574 := Oom.fuse_right _ _ _ _ _ _ q180 q158 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q575 := Oom.fuse_left _ _ _ _ _ _ q574 (Oom.L 65536) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q576 := Oom.fuse_cancel _ _ _ _ _ _ q575 q217 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q577 := Oom.fuse_both _ _ _ _ _ _ q576 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                                    have q581 := fun (q544 : Oom.Miss false q545 → False) (q546 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                                      (Oom.L 65536) Oom.dotZ)) → Oom.Miss false q222 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q218) → Oom.Miss false q15 → Oom.Miss true (Oom.dot
                                                                      (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q217 (Oom.dot (Int.negSucc 0) (Oom.L 65536) q14))) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
                                                                      (Int.negSucc 0) q217 (Oom.dot (Int.negSucc 0) (Oom.L 65536) q159))) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q217 (Oom.dot (Int.negSucc 0)
                                                                      (Oom.L 65536) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) → False) (q547 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                                      (Oom.L 65536) Oom.dotZ))) (q548 : Oom.Miss false q163) (q549 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) q162)))
                                                                      (q550 : Oom.Miss false q15) (q551 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) q164))) (q552 : Oom.Miss true (Oom.dot
                                                                      (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) q165))) => have q555 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 3) (Oom.dot (Int.negSucc 0)
                                                                      (Oom.L 65536) Oom.dotZ) rfl q547 :); have q579 := (fun (q554 : Oom.Holds false q545) => have q559 := (Oom.fuse_pos _ _ _ _ _ _ q558 (@Eq.refl Bool true)
                                                                      (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q548 q554 :); have q563 := (Oom.fuse_pos _ _ _ _ _ _ q562 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                                      (@Eq.refl Bool true) false _ q549 q554 :); have q568 := (Oom.fuse_pos _ _ _ _ _ _ q567 rfl rfl rfl true _ q551 q554 :);
                                                                      have q573 := (Oom.fuse_pos _ _ _ _ _ _ q572 rfl rfl rfl true _ q547 q554 :); have q578 := (Oom.fuse_pos _ _ _ _ _ _ q577 rfl rfl rfl true _ q552 q554 :);
                                                                      (q546 q555 q559 q563 q550 q568 q573 q578 :) :); (Oom.pivot _ _ (fun (q553 : Oom.Miss false q545) => q544 q553) q579 :)
                                                                    have q582 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                                                                    have q595 := Oom.fuse_right _ _ _ _ _ _ q18 (Oom.L 65536) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q596 := Oom.fuse_right _ _ _ _ _ _ q595 q217 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q597 := Oom.fuse_cancel _ _ _ _ _ _ q596 q188 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                                    have q598 := Oom.fuse_both _ _ _ _ _ _ q597 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                                    have q600 := Oom.fuse_right _ _ _ _ _ _ q175 (Oom.L 65536) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q601 := Oom.fuse_right _ _ _ _ _ _ q600 q217 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q602 := Oom.fuse_cancel _ _ _ _ _ _ q601 q188 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q603 := Oom.fuse_both _ _ _ _ _ _ q602 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                                    have q605 := Oom.fuse_right _ _ _ _ _ _ q202 (Oom.L 65536) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q606 := Oom.fuse_right _ _ _ _ _ _ q605 q217 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q607 := Oom.fuse_cancel _ _ _ _ _ _ q606 q188 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q608 := Oom.fuse_both _ _ _ _ _ _ q607 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                                    have q610 := Oom.fuse_right _ _ _ _ _ _ q180 (Oom.L 65536) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q611 := Oom.fuse_right _ _ _ _ _ _ q610 q217 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                                    have q612 := Oom.fuse_cancel _ _ _ _ _ _ q611 q188 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                                    have q613 := Oom.fuse_both _ _ _ _ _ _ q612 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                                                    have q616 := fun (q583 : Oom.Miss false q219 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                                      (Oom.L 65536) Oom.dotZ)) → Oom.Miss false q222 → False) (q584 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q191) → Oom.Miss false q15 → Oom.Miss true (Oom.dot
                                                                      (Int.negSucc 0) Oom.dotU q192) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q188 q159)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU
                                                                      (Oom.dot (Int.negSucc 0) q188 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q585 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                                      (Oom.L 65536) Oom.dotZ))) (q586 : Oom.Miss false q222) (q587 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q218)) (q588 : Oom.Miss false q15) (q589 : Oom.Miss true
                                                                      (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q217 (Oom.dot (Int.negSucc 0) (Oom.L 65536) q14)))) (q590 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU
                                                                      (Oom.dot (Int.negSucc 0) q217 (Oom.dot (Int.negSucc 0) (Oom.L 65536) q159)))) (q591 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q217 (Oom.dot
                                                                      (Int.negSucc 0) (Oom.L 65536) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))) => have q593 := (fun (q592 : Oom.Miss false q219) => q583 q592 q585 q586 :);
                                                                      have q615 := (fun (q594 : Oom.Holds false q219) => have q599 := (Oom.fuse_pos _ _ _ _ _ _ q598 rfl rfl rfl false _ q587 q594 :);
                                                                      have q604 := (Oom.fuse_pos _ _ _ _ _ _ q603 rfl rfl rfl true _ q589 q594 :); have q609 := (Oom.fuse_pos _ _ _ _ _ _ q608 rfl rfl rfl true _ q590 q594 :);
                                                                      have q614 := (Oom.fuse_pos _ _ _ _ _ _ q613 rfl rfl rfl true _ q591 q594 :); (q584 q599 q588 q604 q609 q614 :) :); (Oom.pivot _ _ q593 q615 :)
                                                                    have q619 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                                                    have q621 := fun (q1 : Nat.lt q3 q9) => have q143 := (Oom.combine _ _ _ q69 q142 (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q144 := (Oom.combine _ _ _ q38 q39
                                                                      (Oom.combine _ _ _ q53 (And.left q55) q143) :); have q502 := (fun (q500 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q57 q258))) => And.left
                                                                      (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q255 q57 _ q258 rfl) q500) :); have q507 := (Oom.combine _ _ _ q487
                                                                      (Oom.combine _ _ _ q499 q142 q502) q506 :); have q512 := (Oom.combine _ _ _ q407 (Oom.combine _ _ _ q422 q469 q507) q511 :); have q514 := (Oom.combine _ _ _ q367
                                                                      (Oom.combine _ _ _ q386 q387 q512) (And.left q513) :); have q515 := (Oom.combine _ _ _ q319 q39 (Oom.combine _ _ _ q340 q341 q514) :);
                                                                      have q516 := (Oom.combine _ _ _ q290 (@Oom.Laws.L_mulRow_lo _ n q3 rfl) q515 :); have q517 := (Oom.combine _ _ _ q215
                                                                      (Oom.FM.Forward.lift3 _ _ _ _ q224 q245 q249 q253) q516 :); have q617 := (Oom.combine _ _ _ q581 q582 (Oom.combine _ _ _ q616 q224 q516) :);
                                                                      have q618 := (Oom.combine _ _ _ q186 q517 (Oom.combine _ _ _ q542 q543 q617) :); (Oom.combine _ _ _ q24 q144 (Oom.combine _ _ _ q156 q618 q619) :)
                                                                    exact Nat.le_of_not_gt q621)

/-- Deliver at i from a priority-earlier equal key, assuming such data
exist and consistency among equal-key records. Don't-care elsewhere. -/
def deliver [LinearOrder α] (keys : Fin n → α) (data : Fin n → Option β) :=
  let filled := fill (reorder keys data)
  reorder (sortIdx keys) filled

theorem deliver_rule [LinearOrder α] {keys : Fin n → α} {x : Fin n → Option β}
    {a : β} {i j : Fin n}
    (le : j ≤ i) (same : keys j = keys i) (anchor : x j = some a)
    (ok : ∀ k, keys k = keys i → (x k).isSome → x k = some a) :
    deliver keys x i = some a := by
  let σ := Tuple.sort keys
  have mono : Monotone (keys ∘ σ) := Tuple.monotone_sort keys
  have early : σ.symm j ≤ σ.symm i := by
    by_contra! late
    have tie := (Tuple.eq_sort_iff.mp (show σ = Tuple.sort keys from rfl)).2 _ _ late
      (by simpa using same.symm)
    simp at tie
    exact tie.not_ge le
  unfold deliver reorder sortIdx
  rw [Tuple.sort_perm]
  apply fill_rule early
  · change x (σ (σ.symm j)) = _
    simpa
  · intro k lk rk
    have lo := mono lk
    have hi := mono rk
    simp only [Function.comp_apply, Equiv.apply_symm_apply, same] at lo hi
    exact ok _ (le_antisymm hi lo)

set_option maxHeartbeats 4000000 in
theorem Gates.deliver_wire [LinearOrder α]
    [Bus α] [Finite (Pin α)] [Bus β] [Finite (Pin β)] {k : ℕ}
    (cmp : Gates (fun p : α × α => p.1 ≤ p.2) k) :
    Gates (fun p : (Fin n → α) × (Fin n → Option β) => deliver p.1 p.2)
      (2 ^ (shield 32) * sortCost n (k + width α + width β)) := by
  unfold deliver
  (suffices q0 : 0 + 0 + sortCost n (0 + 0 + k + width α + width (Option β)) + 65536 * (1 + width β) * n + (0 + sortCost n (0 + 0 + k + width α + width (Fin n)) + 0 + sortCost n (0 + 0 + 128 * (1 + Nat.clog 2 n) + width (Fin n) + width
     (Option β))) ≤ 2 ^ shield 32 * sortCost n (k + width α + width β) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4 qi5
      have q1 := @Cost.own ((Fin n → α) × (Fin n → Option β)) instBusProd
      have q2 := Cost.pair (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q1) (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q1)
      have q3 := @Cost.fst _ _ _ _ _ _ _ (fun s => s) (@Cost.own (α × α) instBusProd)
      have q4 := @Cost.snd _ _ _ _ _ _ _ (fun s => s) (@Cost.own (α × α) instBusProd)
      have q5 := @reorder_wire n _ _ _ _ _ qi3 (@instFinitePinOption _ _ qi5) _ (Cost.map (Cost.pair q3 q4) cmp)
      have q6 := @Cost.last ((Fin n → α) × (Fin n → Option β)) (Fin n → Option β) instBusForall (Deck.own ((Fin n → α) × (Fin n → Option β))) (fun s => fill (reorder s.1 s.2))
      have q7 := @sortIdx_wire n _ _ _ qi3 _ (Cost.map (Cost.pair q3 q4) cmp)
      have q8 := @Cost.weaken _ _ _ (Fin n → Option β) _ instBusForall _ (fun s => s) q1 (fun s => fill (reorder s.1 s.2))
      have q9 := @Cost.fst _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Fin n × Fin n) instBusProd)
      have q10 := @Cost.snd _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Fin n × Fin n) instBusProd)
      have q11 := @reorder_wire n _ _ _ _ _ (@instFinitePinFin n) (@instFinitePinOption _ _ qi5) _ (Cost.map (Cost.pair q9 q10) (@fin_le n))
      have q12 := Cost.map (Cost.pair (Cost.map (Cost.fst q8) q7) q6) q11
      have q13 := Cost.bind (Cost.map (Cost.map q2 q5) (@fill_wire _ n _ qi5)) q12
      exact Cost.le q13 q0)); (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1 _ qi2 qi3
                               let q2 := k + width α + width β
                               let q3 := sortCost n q2
                               let q4 := 2 ^ shield 32 * q3
                               let q5 := 0 + 0 + k
                               let q6 := q5 + width α
                               let q7 := q6 + width (Option β)
                               let q8 := sortCost n q7
                               let q9 := 0 + 0 + q8
                               let q10 := 1 + width β
                               let q11 := 65536 * q10 * n
                               let q12 := q9 + q11
                               let q13 := q6 + width (Fin n)
                               let q14 := sortCost n q13
                               let q15 := 0 + q14
                               let q16 := q15 + 0
                               let q17 := 1 + Nat.clog 2 n
                               let q18 := 128 * q17
                               let q19 := 0 + 0 + q18
                               let q20 := q19 + width (Fin n)
                               let q21 := q20 + width (Option β)
                               let q22 := sortCost n q21
                               let q23 := q16 + q22
                               let q24 := q12 + q23
                               have q30 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 27)
                               have q31 := Oom.fuse_cancel _ _ _ _ _ _ q30 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q32 := Oom.fuse_both _ _ _ _ _ _ q31 Oom.dotU (Int.ofNat 0) (Int.negSucc 26) (Int.negSucc 0) rfl
                               have q35 := fun (q25 : Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q26 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                 (Oom.L 1) Oom.dotZ)) → False) => have q28 := (fun (q27 : Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q25 q27 :); have q34 := (fun (q29 : Oom.Holds true
                                 (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q33 := (Oom.fuse_pos _ _ _ _ _ _ q32 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q29 :);
                                 (q26 q33 :) :); (Oom.pivot _ _ q28 q34 :)
                               let q37 := Oom.dot (Int.negSucc 64) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ)
                               let q39 := Oom.dot (Int.ofNat 1) (Oom.L n) Oom.dotZ
                               let q40 := Oom.dot (Int.negSucc 26) Oom.dotU q39
                               let q41 := Oom.dot (Int.ofNat 1) (Oom.L n) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                               have q45 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 92)
                               have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.negSucc 26) (Int.negSucc 64) (Int.negSucc 0) rfl
                               have q49 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                               have q50 := Oom.fuse_left _ _ _ _ _ _ q49 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.negSucc 76) (Int.negSucc 64) (Int.negSucc 141) rfl
                               have q57 := fun (q36 : Oom.Miss false q37 → Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q38 : Oom.Miss true q40 → Oom.Miss true (Oom.dot
                                 (Int.negSucc 76) Oom.dotU q41) → Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q42 : Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot
                                 (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q53 := (Oom.weaken true true (Int.negSucc 141) (Int.negSucc 26) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q42 :); have q55 := (fun
                                 (q44 : Oom.Holds false q37) => have q48 := (Oom.fuse_pos _ _ _ _ _ _ q47 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q44 :);
                                 have q54 := (Oom.fuse_pos _ _ _ _ _ _ q52 rfl rfl rfl true _ q53 q44 :); (q38 q48 q54 q42 :) :); (Oom.pivot _ _ (fun (q43 : Oom.Miss false q37) => q36 q43 q42) q55 :)
                               let q59 := Oom.L (1 + n)
                               let q60 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q59 (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ))
                               let q62 := Oom.dot (Int.negSucc 0) q59 Oom.dotZ
                               let q63 := Oom.dot (Int.negSucc 64) Oom.dotU q62
                               let q64 := Oom.dot (Int.negSucc 0) q59 q39
                               let q65 := Oom.dot (Int.negSucc 49) Oom.dotU q64
                               let q66 := Oom.dot (Int.negSucc 0) q59 q41
                               let q67 := Oom.dot (Int.negSucc 76) Oom.dotU q66
                               have q72 := Oom.fuse_right _ _ _ _ _ _ q49 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.negSucc 64) (Int.ofNat 0) (Int.negSucc 64) rfl
                               have q76 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 50)
                               have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.negSucc 49) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q82 := Oom.fuse_cancel _ _ _ _ _ _ q51 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q83 := Oom.fuse_both _ _ _ _ _ _ q82 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) rfl
                               have q87 := fun (q58 : Oom.Miss false q60 → False) (q61 : Oom.Miss false q63 → Oom.Miss true q65 → Oom.Miss true q67 → Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot (Int.ofNat 1)
                                 (Oom.L 1) Oom.dotZ)) → False) (q68 : Oom.Miss false q37) (q69 : Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q81 := (Oom.weaken true true
                                 (Int.negSucc 76) (Int.negSucc 26) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q69 :); have q85 := (fun (q71 : Oom.Holds false q60) => have q75 := (Oom.fuse_pos _ _ _ _ _ _ q74 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q68 q71 :); have q80 := (Oom.fuse_pos _ _ _ _ _ _ q79 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q71 :);
                                 have q84 := (Oom.fuse_pos _ _ _ _ _ _ q83 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q81 q71 :); (q61 q75 q80 q84 q69 :) :);
                                 (Oom.pivot _ _ (fun (q70 : Oom.Miss false q60) => q58 q70) q85 :)
                               have q88 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + n)))
                               let q90 := Oom.L (Nat.clog 2 n)
                               let q91 := Oom.dot (Int.ofNat 1) q90 Oom.dotZ
                               let q92 := Oom.dot (Int.negSucc 26) Oom.dotU q91
                               have q101 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1)
                               have q102 := Oom.fuse_left _ _ _ _ _ _ q101 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 q90 (Int.negSucc 2) (Int.ofNat 1) rfl
                               have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.negSucc 91) (Int.negSucc 26) (Int.negSucc 172) rfl
                               have q107 := Oom.fuse_left _ _ _ _ _ _ q101 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q108 := Oom.fuse_left _ _ _ _ _ _ q107 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q109 := Oom.fuse_cancel _ _ _ _ _ _ q108 q90 (Int.negSucc 2) (Int.ofNat 1) rfl
                               have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.negSucc 94) (Int.negSucc 26) (Int.negSucc 175) rfl
                               have q113 := Oom.fuse_left _ _ _ _ _ _ q101 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q114 := Oom.fuse_left _ _ _ _ _ _ q113 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q115 := Oom.fuse_left _ _ _ _ _ _ q114 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 q90 (Int.negSucc 2) (Int.ofNat 1) rfl
                               have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.negSucc 76) (Int.negSucc 26) (Int.negSucc 157) rfl
                               have q120 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
                               have q121 := Oom.fuse_left _ _ _ _ _ _ q120 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q122 := Oom.fuse_left _ _ _ _ _ _ q121 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 q90 (Int.negSucc 1) (Int.ofNat 1) rfl
                               have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.negSucc 49) (Int.negSucc 26) (Int.negSucc 103) rfl
                               have q128 := Oom.fuse_left _ _ _ _ _ _ q120 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q129 := Oom.fuse_cancel _ _ _ _ _ _ q128 q90 (Int.negSucc 1) (Int.ofNat 1) rfl
                               have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.negSucc 64) (Int.negSucc 26) (Int.negSucc 118) rfl
                               have q132 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 55)
                               have q133 := Oom.fuse_cancel _ _ _ _ _ _ q132 q90 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.negSucc 27) (Int.negSucc 26) (Int.negSucc 0) rfl
                               have q137 := Oom.fuse_cancel _ _ _ _ _ _ q50 q90 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.negSucc 26) (Int.negSucc 26) (Int.negSucc 53) rfl
                               have q141 := fun (q89 : Oom.Miss false q63 → Oom.Miss true q92 → Oom.Miss true q65 → Oom.Miss true q67 → Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False)
                                 (q93 : Oom.Miss true (Oom.dot (Int.negSucc 91) Oom.dotU (Oom.dot (Int.negSucc 2) q90 q62)) → Oom.Miss true (Oom.dot (Int.negSucc 94) Oom.dotU (Oom.dot (Int.negSucc 2) q90 q64)) → Oom.Miss true (Oom.dot
                                 (Int.negSucc 76) Oom.dotU (Oom.dot (Int.negSucc 2) q90 q66)) → Oom.Miss true (Oom.dot (Int.negSucc 49) Oom.dotU (Oom.dot (Int.negSucc 1) q90 q64)) → Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q90 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.negSucc 64) Oom.dotU (Oom.dot (Int.negSucc 1) q90 q62)) → Oom.Miss true (Oom.dot (Int.negSucc 27) Oom.dotU
                                 (Oom.dot (Int.negSucc 0) q90 Oom.dotZ)) → False) (q94 : Oom.Miss false q63) (q95 : Oom.Miss true q65) (q96 : Oom.Miss true q67) (q97 : Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot (Int.ofNat 1)
                                 (Oom.L 1) Oom.dotZ))) => have q99 := (fun (q98 : Oom.Miss true q92) => q89 q94 q98 q95 q96 q97 :); have q105 := (Oom.weaken true false (Int.negSucc 172) (Int.negSucc 64) q62 rfl q94 :);
                                 have q111 := (Oom.weaken true true (Int.negSucc 175) (Int.negSucc 49) q64 rfl q95 :); have q118 := (Oom.weaken true true (Int.negSucc 157) (Int.negSucc 76) q66 rfl q96 :); have q125 := (Oom.weaken true true
                                 (Int.negSucc 103) (Int.negSucc 49) q64 rfl q95 :); have q127 := (Oom.weaken true false (Int.negSucc 118) (Int.negSucc 64) q62 rfl q94 :); have q136 := (Oom.weaken true true (Int.negSucc 53) (Int.negSucc 26)
                                 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q97 :); have q140 := (fun (q100 : Oom.Holds true q92) => have q106 := (Oom.fuse_pos _ _ _ _ _ _ q104 rfl rfl rfl true _ q105 q100 :);
                                 have q112 := (Oom.fuse_pos _ _ _ _ _ _ q110 rfl rfl rfl true _ q111 q100 :); have q119 := (Oom.fuse_pos _ _ _ _ _ _ q117 rfl rfl rfl true _ q118 q100 :);
                                 have q126 := (Oom.fuse_pos _ _ _ _ _ _ q124 rfl rfl rfl true _ q125 q100 :); have q131 := (Oom.fuse_pos _ _ _ _ _ _ q130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q127 q100 :);
                                 have q135 := (Oom.fuse_pos _ _ _ _ _ _ q134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q100 :); have q139 := (Oom.fuse_pos _ _ _ _ _ _ q138
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q136 q100 :); (q93 q106 q112 q119 q126 q139 q131 q135 :) :); (Oom.pivot _ _ q99 q140 :)
                               let q143 := Oom.L q17
                               let q144 := Oom.dot (Int.ofNat 1) q143 Oom.dotZ
                               let q145 := Oom.dot (Int.ofNat 0) Oom.dotU q144
                               let q147 := Oom.dot (Int.negSucc 2) q143 q62
                               let q148 := Oom.dot (Int.negSucc 91) Oom.dotU q147
                               let q149 := Oom.dot (Int.negSucc 2) q143 q64
                               let q150 := Oom.dot (Int.negSucc 94) Oom.dotU q149
                               let q151 := Oom.dot (Int.negSucc 2) q143 q66
                               let q152 := Oom.dot (Int.negSucc 76) Oom.dotU q151
                               let q153 := Oom.dot (Int.negSucc 49) Oom.dotU (Oom.dot (Int.negSucc 1) q143 q64)
                               let q154 := Oom.dot (Int.negSucc 1) q143 q62
                               let q155 := Oom.dot (Int.negSucc 64) Oom.dotU q154
                               let q156 := Oom.dot (Int.negSucc 0) q143 Oom.dotZ
                               have q164 := Oom.fuse_left _ _ _ _ _ _ q49 q90 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q165 := Oom.fuse_cancel _ _ _ _ _ _ q164 q143 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q166 := Oom.fuse_both _ _ _ _ _ _ q165 Oom.dotU (Int.negSucc 26) (Int.ofNat 0) (Int.negSucc 26) rfl
                               have q168 := Oom.fuse_cancel _ _ _ _ _ _ q115 q143 (Int.negSucc 2) (Int.ofNat 1) rfl
                               have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) rfl
                               have q171 := Oom.fuse_cancel _ _ _ _ _ _ q122 q143 (Int.negSucc 1) (Int.ofNat 1) rfl
                               have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.negSucc 49) (Int.ofNat 0) (Int.negSucc 49) rfl
                               have q174 := Oom.fuse_cancel _ _ _ _ _ _ q128 q143 (Int.negSucc 1) (Int.ofNat 1) rfl
                               have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.negSucc 64) (Int.ofNat 0) (Int.negSucc 64) rfl
                               have q177 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 28)
                               have q178 := Oom.fuse_cancel _ _ _ _ _ _ q177 q143 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.negSucc 27) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q181 := Oom.fuse_cancel _ _ _ _ _ _ q102 q143 (Int.negSucc 2) (Int.ofNat 1) rfl
                               have q182 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.negSucc 91) (Int.ofNat 0) (Int.negSucc 91) rfl
                               have q185 := Oom.fuse_cancel _ _ _ _ _ _ q108 q143 (Int.negSucc 2) (Int.ofNat 1) rfl
                               have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.negSucc 94) (Int.ofNat 0) (Int.negSucc 94) rfl
                               have q189 := Oom.fuse_cancel _ _ _ _ _ _ q50 q143 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q190 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.negSucc 26) (Int.ofNat 0) (Int.negSucc 26) rfl
                               have q194 := fun (q142 : Oom.Miss false q145 → False) (q146 : Oom.Miss true q148 → Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q143 q91)) → Oom.Miss true q150 → Oom.Miss true q152 → Oom.Miss true q153 → Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot (Int.negSucc 0) q143 (Oom.dot (Int.ofNat 1)
                                 (Oom.L 1) Oom.dotZ))) → Oom.Miss false q155 → Oom.Miss true (Oom.dot (Int.negSucc 27) Oom.dotU q156) → False) (q157 : Oom.Miss false q63) (q158 : Oom.Miss true q92) (q159 : Oom.Miss true q65)
                                 (q160 : Oom.Miss true q67) (q161 : Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q183 := (Oom.weaken true false (Int.negSucc 91)
                                 (Int.negSucc 64) q62 rfl q157 :); have q187 := (Oom.weaken true true (Int.negSucc 94) (Int.negSucc 49) q64 rfl q159 :); have q192 := (fun (q163 : Oom.Holds false q145) =>
                                 have q167 := (Oom.fuse_pos _ _ _ _ _ _ q166 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q158 q163 :); have q170 := (Oom.fuse_pos _ _ _ _ _ _ q169 rfl rfl rfl true _ q160 q163 :);
                                 have q173 := (Oom.fuse_pos _ _ _ _ _ _ q172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q159 q163 :); have q176 := (Oom.fuse_pos _ _ _ _ _ _ q175 rfl rfl rfl false _ q157 q163 :);
                                 have q180 := (Oom.fuse_pos _ _ _ _ _ _ q179 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q163 :); have q184 := (Oom.fuse_pos _ _ _ _ _ _ q182 rfl rfl rfl true _ q183 q163 :);
                                 have q188 := (Oom.fuse_pos _ _ _ _ _ _ q186 rfl rfl rfl true _ q187 q163 :); have q191 := (Oom.fuse_pos _ _ _ _ _ _ q190 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q161 q163 :);
                                 (q146 q184 q167 q188 q170 q173 q191 q176 q180 :) :); (Oom.pivot _ _ (fun (q162 : Oom.Miss false q145) => q142 q162) q192 :)
                               have q195 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q17))
                               have q196 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                               have q197 := Oom.fuse_left _ _ _ _ _ _ q196 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q198 := Oom.fuse_cancel _ _ _ _ _ _ q197 q143 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q199 := Oom.fuse_both _ _ _ _ _ _ q198 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q200 := Oom.fuse_neg _ _ _ _ _ _ q199 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q49 _ _ _ rfl) _ _ _ _ rfl) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true))))
                               have q201 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q143 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q195 q200
                               let q203 := 2 ^ shield 64 * (1 + n)
                               let q204 := q17 ^ 2
                               let q205 := q203 * q204
                               let q206 := Oom.L q205
                               let q207 := Oom.dot (Int.ofNat 64) Oom.dotU (Oom.dot (Int.negSucc 0) q206 (Oom.dot (Int.ofNat 2) q143 (Oom.dot (Int.ofNat 1) q59 Oom.dotZ)))
                               let q209 := Oom.dot (Int.ofNat 1) q206 q154
                               let q210 := Oom.dot (Int.negSucc 83) Oom.dotU q209
                               let q211 := Oom.dot (Int.ofNat 1) q206 (Oom.dot (Int.negSucc 2) q143 (Oom.dot (Int.ofNat 1) q90 q62))
                               let q212 := Oom.dot (Int.negSucc 90) Oom.dotU q211
                               let q213 := Oom.dot (Int.ofNat 1) q206 (Oom.dot (Int.negSucc 2) q143 (Oom.dot (Int.negSucc 0) q59 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
                               let q214 := Oom.dot (Int.negSucc 90) Oom.dotU q213
                               let q215 := Oom.dot (Int.ofNat 1) q206 q147
                               let q216 := Oom.dot (Int.negSucc 91) Oom.dotU q215
                               have q227 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
                               have q228 := Oom.fuse_cancel _ _ _ _ _ _ q227 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q229 := Oom.fuse_cancel _ _ _ _ _ _ q228 q143 (Int.negSucc 1) (Int.ofNat 2) rfl
                               have q230 := Oom.fuse_cancel _ _ _ _ _ _ q229 q206 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q231 := Oom.fuse_both _ _ _ _ _ _ q230 Oom.dotU (Int.negSucc 83) (Int.ofNat 64) (Int.negSucc 0) rfl
                               have q233 := Oom.fuse_cancel _ _ _ _ _ _ q49 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q234 := Oom.fuse_left _ _ _ _ _ _ q233 q90 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q235 := Oom.fuse_both _ _ _ _ _ _ q234 q143 (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q236 := Oom.fuse_cancel _ _ _ _ _ _ q235 q206 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.negSucc 90) (Int.ofNat 64) (Int.negSucc 26) rfl
                               have q239 := Oom.fuse_cancel _ _ _ _ _ _ q50 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q240 := Oom.fuse_both _ _ _ _ _ _ q239 q143 (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) rfl
                               have q241 := Oom.fuse_cancel _ _ _ _ _ _ q240 q206 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.negSucc 90) (Int.ofNat 64) (Int.negSucc 26) (@Eq.refl ℤ (Int.negSucc 26))
                               have q244 := Oom.fuse_both _ _ _ _ _ _ q233 q143 (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) rfl
                               have q245 := Oom.fuse_cancel _ _ _ _ _ _ q244 q206 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q246 := Oom.fuse_both _ _ _ _ _ _ q245 Oom.dotU (Int.negSucc 91) (Int.ofNat 64) (Int.negSucc 27) (@Eq.refl ℤ (Int.negSucc 27))
                               have q251 := fun (q202 : Oom.Miss false q207 → False)
                                 (q208 : Oom.Miss true q148 → Oom.Miss true q210 → Oom.Miss true q212 → Oom.Miss true q150 → Oom.Miss true q152 → Oom.Miss true q153 → Oom.Miss true q214 → Oom.Miss false q155 → Oom.Miss true q216 → False)
                                 (q217 : Oom.Miss true q148) (q218 : Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot (Int.negSucc 0) q143 q91))) (q219 : Oom.Miss true q150) (q220 : Oom.Miss true q152) (q221 : Oom.Miss true q153)
                                 (q222 : Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot (Int.negSucc 0) q143 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q223 : Oom.Miss false q155) (q224 : Oom.Miss true (Oom.dot
                                 (Int.negSucc 27) Oom.dotU q156)) => have q249 := (fun (q226 : Oom.Holds false q207) => have q232 := (Oom.fuse_pos _ _ _ _ _ _ q231 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q226 :);
                                 have q238 := (Oom.fuse_pos _ _ _ _ _ _ q237 rfl rfl rfl true _ q218 q226 :); have q243 := (Oom.fuse_pos _ _ _ _ _ _ q242 rfl rfl rfl true _ q222 q226 :); have q247 := (Oom.fuse_pos _ _ _ _ _ _ q246
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q224 q226 :); (q208 q217 q232 q238 q219 q220 q221 q243 q223 q247 :) :);
                                 (Oom.pivot _ _ (fun (q225 : Oom.Miss false q207) => q202 q225) q249 :)
                               let q253 := Oom.L q204
                               let q254 := Oom.L q203
                               let q256 := Oom.dot (Int.negSucc 0) q206 Oom.dotZ
                               let q257 := Oom.dot (Int.negSucc 0) Oom.dotU q256
                               have q259 := fun (q252 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q206 (Oom.dot (Int.ofNat 1) q253 (Oom.dot (Int.ofNat 1) q254 Oom.dotZ))))) (q255 : Oom.Miss false q257) =>
                                 And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q205)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q206 _ _ _ (@Oom.Order.step _ _ q254 q253 _ _ rfl) rfl) q252) q255
                               have q260 := Oom.fuse_right _ _ _ _ _ _ q196 q59 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q261 := Oom.fuse_left _ _ _ _ _ _ q260 q254 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q262 := Oom.fuse_right _ _ _ _ _ _ q261 q143 (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                               have q263 := Oom.fuse_left _ _ _ _ _ _ q262 q253 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q264 := Oom.fuse_cancel _ _ _ _ _ _ q263 q206 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.ofNat 0) (Int.ofNat 64) (Int.negSucc 63) rfl
                               have q266 := Oom.fuse_left _ _ _ _ _ _ q49 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q267 := Oom.fuse_left _ _ _ _ _ _ q266 q254 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q268 := Oom.fuse_cancel _ _ _ _ _ _ q267 q143 (Int.negSucc 1) (Int.ofNat 2) rfl
                               have q269 := Oom.fuse_cancel _ _ _ _ _ _ q268 q253 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.negSucc 63) (Int.ofNat 0) (Int.negSucc 63) rfl
                               let q273 := Oom.dot (Int.negSucc 0) q254 Oom.dotZ
                               let q274 := Oom.dot (Int.negSucc 0) Oom.dotU q273
                               have q276 := fun (q271 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q254 (Oom.dot (Int.ofNat 1) q59 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 64)) Oom.dotZ)))))
                                 (q272 : Oom.Miss false q274) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q203)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q254 _ _ _ (@Oom.Order.step _ _ _ q59 _ _ rfl) rfl) q271) q272
                               have q277 := Oom.fuse_left _ _ _ _ _ _ q196 (Oom.L (2 ^ shield 64)) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q278 := Oom.fuse_cancel _ _ _ _ _ _ q277 q59 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q279 := Oom.fuse_cancel _ _ _ _ _ _ q278 q254 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q280 := Oom.fuse_both _ _ _ _ _ _ q279 Oom.dotU (Int.ofNat 0) (Int.ofNat 64) (Int.negSucc 63) (@Eq.refl ℤ (Int.negSucc 63))
                               have q281 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 64))
                               have q282 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 64) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 64)) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (shield_eq 64)))
                               have q283 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.V (shield 64)) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q284 := Oom.fuse_both _ _ _ _ _ _ q283 Oom.dotU (Int.negSucc 63) (Int.ofNat 64) (Int.ofNat 0) rfl
                               have q285 := Oom.fuse_pos _ _ _ _ _ _ q284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q282
                               have q286 := Oom.fuse_left _ _ _ _ _ _ q196 (Oom.V (shield 64)) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q287 := Oom.fuse_cancel _ _ _ _ _ _ q286 (Oom.L (2 ^ shield 64)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU (Int.ofNat 0) (Int.ofNat 64) (Int.negSucc 63) (@Eq.refl ℤ (Int.negSucc 63))
                               have q289 := Oom.fuse_neg _ _ _ _ _ _ q288 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q285
                               have q290 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 64)) (Oom.dot (Int.ofNat 1) (Oom.V (shield 64)) Oom.dotZ)))) _ q281 q289
                               have q291 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (2 ^ shield 64)) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.negSucc 63) (Int.ofNat 64) (Int.ofNat 0) rfl
                               have q293 := Oom.fuse_pos _ _ _ _ _ _ q292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q290)
                               have q294 := Oom.fuse_neg _ _ _ _ _ _ q280 rfl rfl rfl false false q293
                               have q295 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + n)))
                               have q296 := Oom.fuse_cancel _ _ _ _ _ _ q197 q59 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q298 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                               have q300 := Oom.fuse_pos _ _ _ _ _ _ q299 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
                               have q301 := Oom.fuse_neg _ _ _ _ _ _ q297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q300
                               have q302 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q59 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q295 q301
                               have q303 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 65)
                               have q304 := Oom.fuse_cancel _ _ _ _ _ _ q303 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q305 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.negSucc 64) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q306 := Oom.fuse_pos _ _ _ _ _ _ q305 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q302)
                               have q307 := Oom.fuse_cancel _ _ _ _ _ _ q260 q254 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.negSucc 0) (Int.ofNat 64) (Int.negSucc 64) (@Eq.refl ℤ (Int.negSucc 64))
                               have q309 := Oom.fuse_neg _ _ _ _ _ _ q308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q306
                               have q310 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q276 q294 q309)
                               have q311 := Oom.fuse_cancel _ _ _ _ _ _ q233 q254 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q312 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.negSucc 63) (Int.ofNat 64) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q313 := Oom.fuse_pos _ _ _ _ _ _ q312 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q310
                               have q314 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q204) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                               have q315 := Oom.fuse_right _ _ _ _ _ _ q196 q143 (Int.ofNat 2) (Int.negSucc 1) rfl
                               have q316 := Oom.fuse_cancel _ _ _ _ _ _ q315 q253 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q317 := Oom.fuse_both _ _ _ _ _ _ q316 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q318 := Oom.fuse_cancel _ _ _ _ _ _ q120 q143 (Int.negSucc 1) (Int.ofNat 1) rfl
                               have q319 := Oom.fuse_both _ _ _ _ _ _ q318 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q320 := Oom.fuse_pos _ _ _ _ _ _ q319 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q201)
                               have q321 := Oom.fuse_neg _ _ _ _ _ _ q317 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q320
                               let q322 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q253 Oom.dotZ)
                               have q323 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q253 (Oom.dot (Int.ofNat 2) q143 Oom.dotZ)))) (Oom.Miss false q322) _ q314
                                 (@Oom.FM.Forward.trivialImp _) q321
                               have q324 := Oom.fuse_pos _ _ _ _ _ _ q270 rfl rfl rfl true _ q313 (Oom.FM.Forward.toHolds _ _ q323)
                               have q325 := Oom.fuse_neg _ _ _ _ _ _ q265 rfl rfl rfl false false q324
                               have q326 := Oom.fuse_pos _ _ _ _ _ _ q175 rfl rfl rfl true _ q306 (Oom.FM.Forward.toHolds _ _ q201)
                               have q327 := Oom.fuse_right _ _ _ _ _ _ q260 q143 (Int.ofNat 2) (Int.negSucc 1) rfl
                               have q328 := Oom.fuse_cancel _ _ _ _ _ _ q327 q206 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q329 := Oom.fuse_both _ _ _ _ _ _ q328 Oom.dotU (Int.negSucc 0) (Int.ofNat 64) (Int.negSucc 64) (@Eq.refl ℤ (Int.negSucc 64))
                               have q330 := Oom.fuse_neg _ _ _ _ _ _ q329 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q326
                               let q332 := Oom.dot (Int.negSucc 63) Oom.dotU q209
                               let q334 := Oom.dot (Int.negSucc 0) q206 q39
                               have q346 := Oom.fuse_left _ _ _ _ _ _ q49 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q347 := Oom.fuse_right _ _ _ _ _ _ q346 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q348 := Oom.fuse_right _ _ _ _ _ _ q347 q143 (Int.negSucc 1) (Int.negSucc 1) rfl
                               have q349 := Oom.fuse_cancel _ _ _ _ _ _ q348 q206 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q350 := Oom.fuse_both _ _ _ _ _ _ q349 Oom.dotU (Int.ofNat 14) (Int.negSucc 63) (Int.negSucc 49) rfl
                               have q352 := Oom.fuse_right _ _ _ _ _ _ q49 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q353 := Oom.fuse_right _ _ _ _ _ _ q352 q143 (Int.negSucc 1) (Int.negSucc 1) rfl
                               have q354 := Oom.fuse_cancel _ _ _ _ _ _ q353 q206 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q355 := Oom.fuse_both _ _ _ _ _ _ q354 Oom.dotU (Int.negSucc 0) (Int.negSucc 63) (Int.negSucc 64) rfl
                               have q360 := fun (q331 : Oom.Miss false q332 → False) (q333 : Oom.Miss true q148 → Oom.Miss true q210 → Oom.Miss true q212 → Oom.Miss true q150 → Oom.Miss true q152 → Oom.Miss true (Oom.dot
                                 (Int.ofNat 14) Oom.dotU q334) → Oom.Miss true q214 → Oom.Miss false q257 → Oom.Miss true q216 → False) (q335 : Oom.Miss true q148) (q336 : Oom.Miss true q210) (q337 : Oom.Miss true q212)
                                 (q338 : Oom.Miss true q150) (q339 : Oom.Miss true q152) (q340 : Oom.Miss true q153) (q341 : Oom.Miss true q214) (q342 : Oom.Miss false q155) (q343 : Oom.Miss true q216) => have q358 := (fun
                                 (q345 : Oom.Holds false q332) => have q351 := (Oom.fuse_pos _ _ _ _ _ _ q350 rfl rfl rfl true _ q340 q345 :); have q356 := (Oom.fuse_pos _ _ _ _ _ _ q355 rfl rfl rfl false _ q342 q345 :);
                                 (q333 q335 q336 q337 q338 q339 q351 q341 q356 q343 :) :); (Oom.pivot _ _ (fun (q344 : Oom.Miss false q332) => q331 q344) q358 :)
                               have q365 := fun (q361 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q206 (Oom.dot (Int.negSucc 0) q253 q273)))) (q362 : Oom.Miss false q274) (q363 : Oom.Miss false q322) =>
                                 Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q206 _ _ _ (@Oom.Order.step _ _ q254 q253 _ q273 rfl) rfl) q361) q362 q363
                               have q366 := Oom.fuse_right _ _ _ _ _ _ q196 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q367 := Oom.fuse_left _ _ _ _ _ _ q366 q254 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q368 := Oom.fuse_right _ _ _ _ _ _ q367 q143 (Int.negSucc 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                               have q369 := Oom.fuse_left _ _ _ _ _ _ q368 q253 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q370 := Oom.fuse_cancel _ _ _ _ _ _ q369 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q371 := Oom.fuse_both _ _ _ _ _ _ q370 Oom.dotU (Int.ofNat 0) (Int.negSucc 63) (Int.ofNat 64) rfl
                               have q372 := Oom.fuse_left _ _ _ _ _ _ q49 q59 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q373 := Oom.fuse_left _ _ _ _ _ _ q372 q254 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q374 := Oom.fuse_cancel _ _ _ _ _ _ q373 q143 (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q375 := Oom.fuse_cancel _ _ _ _ _ _ q374 q253 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q376 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.ofNat 64) (Int.ofNat 0) (Int.ofNat 64) rfl
                               have q381 := fun (q377 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q254 (Oom.dot (Int.negSucc 0) q59 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 64)) Oom.dotZ)))))
                                 (q378 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 64)) Oom.dotZ))) (q379 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q62)) =>
                                 Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q254 _ _ _ (@Oom.Order.step _ _ _ q59 _ _ rfl) rfl) q377) q378 q379
                               have q382 := Oom.fuse_left _ _ _ _ _ _ q196 (Oom.L (2 ^ shield 64)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q383 := Oom.fuse_cancel _ _ _ _ _ _ q382 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q384 := Oom.fuse_cancel _ _ _ _ _ _ q383 q254 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q385 := Oom.fuse_both _ _ _ _ _ _ q384 Oom.dotU (Int.ofNat 0) (Int.negSucc 63) (Int.ofNat 64) (@Eq.refl ℤ (Int.ofNat 64))
                               have q386 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 64))
                               have q387 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 63) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 64)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 64)))
                               have q388 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.V (shield 64)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q389 := Oom.fuse_both _ _ _ _ _ _ q388 Oom.dotU (Int.ofNat 64) (Int.negSucc 63) (Int.ofNat 0) rfl
                               have q390 := Oom.fuse_pos _ _ _ _ _ _ q389 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q387
                               have q391 := Oom.fuse_left _ _ _ _ _ _ q196 (Oom.V (shield 64)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q392 := Oom.fuse_cancel _ _ _ _ _ _ q391 (Oom.L (2 ^ shield 64)) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.ofNat 0) (Int.negSucc 63) (Int.ofNat 64) (@Eq.refl ℤ (Int.ofNat 64))
                               have q394 := Oom.fuse_neg _ _ _ _ _ _ q393 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q390
                               have q395 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 64)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 64)) Oom.dotZ)))) _ q386 q394
                               have q396 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (2 ^ shield 64)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q397 := Oom.fuse_both _ _ _ _ _ _ q396 Oom.dotU (Int.ofNat 64) (Int.negSucc 63) (Int.ofNat 0) rfl
                               have q398 := Oom.fuse_pos _ _ _ _ _ _ q397 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q395)
                               have q399 := Oom.fuse_neg _ _ _ _ _ _ q385 rfl rfl rfl false false q398
                               have q400 := Oom.fuse_cancel _ _ _ _ _ _ q303 (Oom.L (2 ^ shield 64)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q401 := Oom.fuse_both _ _ _ _ _ _ q400 Oom.dotU (Int.negSucc 0) (Int.negSucc 63) (Int.negSucc 0) rfl
                               have q402 := Oom.fuse_pos _ _ _ _ _ _ q401 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q395)
                               let q403 := Oom.dot (Int.negSucc 63) Oom.dotU (Oom.dot (Int.ofNat 1) q254 q62)
                               have q404 := Oom.FM.Forward.constImp (Oom.Miss false q403) _ q402
                               have q405 := Oom.FM.Forward.lift3 _ _ _ _ q381 q399 q404 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q62 _ _ q233 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q302)))
                               have q406 := Oom.fuse_cancel _ _ _ _ _ _ q49 q59 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q407 := Oom.fuse_cancel _ _ _ _ _ _ q406 q254 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q408 := Oom.fuse_both _ _ _ _ _ _ q407 Oom.dotU (Int.ofNat 64) (Int.negSucc 63) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q409 := Oom.fuse_pos _ _ _ _ _ _ q408 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q405)
                               have q410 := Oom.fuse_pos _ _ _ _ _ _ q376 rfl rfl rfl true _ q409 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powRow_lo q17 _ q204 (@Eq.refl ℕ q204) 2 (@Eq.refl ℕ 2) (@Eq.refl Bool true)))
                               have q411 := Oom.fuse_neg _ _ _ _ _ _ q371 rfl rfl rfl false false q410
                               have q412 := Oom.fuse_cancel _ _ _ _ _ _ q352 q254 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q413 := Oom.fuse_both _ _ _ _ _ _ q412 Oom.dotU (Int.negSucc 0) (Int.negSucc 63) (Int.negSucc 64) rfl
                               have q414 := Oom.fuse_pos _ _ _ _ _ _ q305 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q302)
                               have q415 := Oom.fuse_pos _ _ _ _ _ _ q413 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q414 (Oom.FM.Forward.toHolds _ _ q405)
                               have q416 := Oom.FM.Forward.constImp (Oom.Miss false q332) _ q415
                               have q417 := Oom.fuse_right _ _ _ _ _ _ q49 q143 (Int.negSucc 1) (Int.negSucc 1) rfl
                               have q418 := Oom.fuse_cancel _ _ _ _ _ _ q417 q253 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q419 := Oom.fuse_both _ _ _ _ _ _ q418 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q420 := Oom.fuse_pos _ _ _ _ _ _ q319 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q201)
                               have q421 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q204) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                               have q422 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q253 (Oom.dot (Int.negSucc 1) q143 Oom.dotZ))) q421
                               have q423 := Oom.fuse_pos _ _ _ _ _ _ q419 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q420 q422
                               have q424 := Oom.FM.Forward.constImp (Oom.Miss false q332) _ q423
                               let q426 := Oom.L (width β)
                               let q427 := Oom.dot (Int.ofNat 1) q426 q149
                               let q428 := Oom.dot (Int.negSucc 76) Oom.dotU q427
                               let q429 := Oom.dot (Int.ofNat 1) q426 q215
                               let q430 := Oom.dot (Int.negSucc 90) Oom.dotU q429
                               let q432 := Oom.dot (Int.negSucc 0) q426 Oom.dotZ
                               let q433 := Oom.dot (Int.negSucc 0) Oom.dotU q432
                               let q434 := Oom.dot (Int.negSucc 0) q426 q256
                               let q435 := Oom.dot (Int.negSucc 0) Oom.dotU q434
                               let q436 := Oom.dot (Int.negSucc 0) q426 q144
                               let q437 := Oom.dot (Int.negSucc 19) Oom.dotU q436
                               let q438 := Oom.dot (Int.negSucc 0) q426 q91
                               let q439 := Oom.dot (Int.negSucc 26) Oom.dotU q438
                               let q440 := Oom.dot (Int.negSucc 0) q426 q334
                               let q441 := Oom.dot (Int.negSucc 30) Oom.dotU q440
                               let q442 := Oom.dot (Int.negSucc 0) q206 q41
                               let q443 := Oom.dot (Int.negSucc 0) q426 q442
                               let q444 := Oom.dot (Int.negSucc 12) Oom.dotU q443
                               let q445 := Oom.dot (Int.negSucc 12) Oom.dotU q334
                               let q446 := Oom.dot (Int.negSucc 0) q426 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                               let q447 := Oom.dot (Int.negSucc 26) Oom.dotU q446
                               have q458 := Oom.fuse_left _ _ _ _ _ _ q196 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q459 := Oom.fuse_cancel _ _ _ _ _ _ q458 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q460 := Oom.fuse_cancel _ _ _ _ _ _ q459 q143 (Int.negSucc 2) (Int.negSucc 2) rfl
                               have q461 := Oom.fuse_right _ _ _ _ _ _ q460 q206 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q462 := Oom.fuse_cancel _ _ _ _ _ _ q461 q426 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q463 := Oom.fuse_both _ _ _ _ _ _ q462 Oom.dotU (Int.negSucc 76) (Int.negSucc 90) (Int.ofNat 14) rfl
                               have q468 := Oom.fuse_right _ _ _ _ _ _ q352 q143 (Int.negSucc 2) (Int.negSucc 2) rfl
                               have q469 := Oom.fuse_right _ _ _ _ _ _ q468 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q470 := Oom.fuse_cancel _ _ _ _ _ _ q469 q426 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q471 := Oom.fuse_both _ _ _ _ _ _ q470 Oom.dotU (Int.negSucc 0) (Int.negSucc 90) (Int.negSucc 91) rfl
                               have q473 := Oom.fuse_cancel _ _ _ _ _ _ q468 q206 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q474 := Oom.fuse_cancel _ _ _ _ _ _ q473 q426 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q475 := Oom.fuse_both _ _ _ _ _ _ q474 Oom.dotU (Int.negSucc 0) (Int.negSucc 90) (Int.negSucc 91) rfl
                               have q477 := Oom.fuse_both _ _ _ _ _ _ q352 q143 (Int.ofNat 1) (Int.negSucc 2) (Int.negSucc 1) rfl
                               have q478 := Oom.fuse_right _ _ _ _ _ _ q477 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q479 := Oom.fuse_cancel _ _ _ _ _ _ q478 q426 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q480 := Oom.fuse_both _ _ _ _ _ _ q479 Oom.dotU (Int.negSucc 19) (Int.negSucc 90) (Int.negSucc 110) rfl
                               have q483 := Oom.fuse_left _ _ _ _ _ _ q352 q90 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q484 := Oom.fuse_right _ _ _ _ _ _ q483 q143 (Int.negSucc 2) (Int.negSucc 2) rfl
                               have q485 := Oom.fuse_right _ _ _ _ _ _ q484 q206 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q486 := Oom.fuse_cancel _ _ _ _ _ _ q485 q426 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q487 := Oom.fuse_both _ _ _ _ _ _ q486 Oom.dotU (Int.negSucc 26) (Int.negSucc 90) (Int.negSucc 117) rfl
                               have q490 := Oom.fuse_right _ _ _ _ _ _ q347 q143 (Int.negSucc 2) (Int.negSucc 2) rfl
                               have q491 := Oom.fuse_cancel _ _ _ _ _ _ q490 q206 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q492 := Oom.fuse_cancel _ _ _ _ _ _ q491 q426 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q493 := Oom.fuse_both _ _ _ _ _ _ q492 Oom.dotU (Int.negSucc 30) (Int.negSucc 90) (Int.negSucc 121) rfl
                               have q496 := Oom.fuse_left _ _ _ _ _ _ q50 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q497 := Oom.fuse_right _ _ _ _ _ _ q496 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q498 := Oom.fuse_right _ _ _ _ _ _ q497 q143 (Int.negSucc 2) (Int.negSucc 2) rfl
                               have q499 := Oom.fuse_cancel _ _ _ _ _ _ q498 q206 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q500 := Oom.fuse_cancel _ _ _ _ _ _ q499 q426 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q501 := Oom.fuse_both _ _ _ _ _ _ q500 Oom.dotU (Int.negSucc 12) (Int.negSucc 90) (Int.negSucc 103) rfl
                               have q505 := Oom.fuse_right _ _ _ _ _ _ q50 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q506 := Oom.fuse_right _ _ _ _ _ _ q505 q143 (Int.negSucc 2) (Int.negSucc 2) rfl
                               have q507 := Oom.fuse_right _ _ _ _ _ _ q506 q206 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q508 := Oom.fuse_cancel _ _ _ _ _ _ q507 q426 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q509 := Oom.fuse_both _ _ _ _ _ _ q508 Oom.dotU (Int.negSucc 26) (Int.negSucc 90) (Int.negSucc 117) rfl
                               have q514 := fun (q425 : Oom.Miss true q148 → Oom.Miss true q210 → Oom.Miss true q212 → Oom.Miss true q150 → Oom.Miss true q152 → Oom.Miss true q428 → Oom.Miss true q430 → Oom.Miss true q214 → Oom.Miss false q257 → Oom.Miss true q216 → False)
                                 (q431 : Oom.Miss false q257 → Oom.Miss false q433 → Oom.Miss false q435 → Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q441 → Oom.Miss true q444 → Oom.Miss true q445 → Oom.Miss true q447 → False)
                                 (q448 : Oom.Miss true q148) (q449 : Oom.Miss true q210) (q450 : Oom.Miss true q212) (q451 : Oom.Miss true q150) (q452 : Oom.Miss true q152) (q453 : Oom.Miss true (Oom.dot (Int.ofNat 14) Oom.dotU q334))
                                 (q454 : Oom.Miss true q214) (q455 : Oom.Miss false q257) (q456 : Oom.Miss true q216) => have q466 := (fun (q457 : Oom.Miss true q430) =>
                                 have q464 := (Oom.fuse_neg _ _ _ _ _ _ q463 rfl rfl rfl true _ q453 q457 :); (q425 q448 q449 q450 q451 q452 q464 q457 q454 q455 q456 :) :); have q481 := (Oom.weaken true true (Int.negSucc 110)
                                 (Int.negSucc 83) q209 rfl q449 :); have q488 := (Oom.weaken true true (Int.negSucc 117) (Int.negSucc 90) q211 rfl q450 :); have q494 := (Oom.weaken true true (Int.negSucc 121)
                                 (Int.negSucc 94) q149 rfl q451 :); have q502 := (Oom.weaken true true (Int.negSucc 103) (Int.negSucc 76) q151 rfl q452 :); have q504 := (Oom.weaken true true (Int.negSucc 12) (Int.ofNat 14) q334 rfl q453 :);
                                 have q510 := (Oom.weaken true true (Int.negSucc 117) (Int.negSucc 90) q213 rfl q454 :); have q513 := (fun (q467 : Oom.Holds true q430) =>
                                 have q472 := (Oom.fuse_pos _ _ _ _ _ _ q471 rfl rfl rfl false _ q456 q467 :); have q476 := (Oom.fuse_pos _ _ _ _ _ _ q475 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q448 q467 :);
                                 have q482 := (Oom.fuse_pos _ _ _ _ _ _ q480 rfl rfl rfl true _ q481 q467 :); have q489 := (Oom.fuse_pos _ _ _ _ _ _ q487 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q488 q467 :);
                                 have q495 := (Oom.fuse_pos _ _ _ _ _ _ q493 rfl rfl rfl true _ q494 q467 :); have q503 := (Oom.fuse_pos _ _ _ _ _ _ q501 rfl rfl rfl true _ q502 q467 :); have q511 := (Oom.fuse_pos _ _ _ _ _ _ q509
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q510 q467 :); (q431 q455 q472 q476 q482 q489 q495 q503 q504 q511 :) :); (Oom.pivot _ _ q466 q513 :)
                               let q516 := Oom.dot (Int.ofNat 1) (Oom.L k) q215
                               let q517 := Oom.dot (Int.negSucc 90) Oom.dotU q516
                               let q519 := Oom.dot (Int.negSucc 0) (Oom.L k) Oom.dotZ
                               let q520 := Oom.dot (Int.negSucc 0) Oom.dotU q519
                               let q521 := Oom.dot (Int.negSucc 0) (Oom.L k) q256
                               let q522 := Oom.dot (Int.negSucc 0) Oom.dotU q521
                               let q523 := Oom.dot (Int.negSucc 0) (Oom.L k) q144
                               let q524 := Oom.dot (Int.negSucc 19) Oom.dotU q523
                               let q525 := Oom.dot (Int.negSucc 0) (Oom.L k) q91
                               let q526 := Oom.dot (Int.negSucc 26) Oom.dotU q525
                               let q527 := Oom.dot (Int.negSucc 0) (Oom.L k) q334
                               let q528 := Oom.dot (Int.negSucc 30) Oom.dotU q527
                               let q529 := Oom.dot (Int.negSucc 0) (Oom.L k) q442
                               let q530 := Oom.dot (Int.negSucc 12) Oom.dotU q529
                               let q531 := Oom.dot (Int.ofNat 1) q426 q334
                               let q532 := Oom.dot (Int.negSucc 0) (Oom.L k) q531
                               let q533 := Oom.dot (Int.negSucc 12) Oom.dotU q532
                               let q534 := Oom.dot (Int.ofNat 1) q426 Oom.dotZ
                               let q535 := Oom.dot (Int.negSucc 0) (Oom.L k) q534
                               let q536 := Oom.dot (Int.negSucc 26) Oom.dotU q535
                               let q537 := Oom.dot (Int.negSucc 0) (Oom.L k) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                               let q538 := Oom.dot (Int.negSucc 26) Oom.dotU q537
                               have q553 := Oom.fuse_cancel _ _ _ _ _ _ q469 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q554 := Oom.fuse_both _ _ _ _ _ _ q553 Oom.dotU (Int.negSucc 0) (Int.negSucc 90) (Int.negSucc 91) rfl
                               have q556 := Oom.fuse_cancel _ _ _ _ _ _ q473 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q557 := Oom.fuse_both _ _ _ _ _ _ q556 Oom.dotU (Int.negSucc 0) (Int.negSucc 90) (Int.negSucc 91) rfl
                               have q559 := Oom.fuse_left _ _ _ _ _ _ q491 q426 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q560 := Oom.fuse_cancel _ _ _ _ _ _ q559 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q561 := Oom.fuse_both _ _ _ _ _ _ q560 Oom.dotU (Int.negSucc 12) (Int.negSucc 90) (Int.negSucc 103) rfl
                               have q564 := Oom.fuse_left _ _ _ _ _ _ q469 q426 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q565 := Oom.fuse_cancel _ _ _ _ _ _ q564 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q566 := Oom.fuse_both _ _ _ _ _ _ q565 Oom.dotU (Int.negSucc 26) (Int.negSucc 90) (Int.negSucc 117) (@Eq.refl ℤ (Int.negSucc 117))
                               have q569 := Oom.fuse_cancel _ _ _ _ _ _ q478 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q570 := Oom.fuse_both _ _ _ _ _ _ q569 Oom.dotU (Int.negSucc 19) (Int.negSucc 90) (Int.negSucc 110) rfl
                               have q573 := Oom.fuse_cancel _ _ _ _ _ _ q485 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q574 := Oom.fuse_both _ _ _ _ _ _ q573 Oom.dotU (Int.negSucc 26) (Int.negSucc 90) (Int.negSucc 117) (@Eq.refl ℤ (Int.negSucc 117))
                               have q577 := Oom.fuse_cancel _ _ _ _ _ _ q491 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q578 := Oom.fuse_both _ _ _ _ _ _ q577 Oom.dotU (Int.negSucc 30) (Int.negSucc 90) (Int.negSucc 121) rfl
                               have q581 := Oom.fuse_cancel _ _ _ _ _ _ q499 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q582 := Oom.fuse_both _ _ _ _ _ _ q581 Oom.dotU (Int.negSucc 12) (Int.negSucc 90) (Int.negSucc 103) rfl
                               have q585 := Oom.fuse_cancel _ _ _ _ _ _ q507 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q586 := Oom.fuse_both _ _ _ _ _ _ q585 Oom.dotU (Int.negSucc 26) (Int.negSucc 90) (Int.negSucc 117) (@Eq.refl ℤ (Int.negSucc 117))
                               have q591 := fun (q515 : Oom.Miss true q148 → Oom.Miss true q210 → Oom.Miss true q212 → Oom.Miss true q150 → Oom.Miss true q152 → Oom.Miss true q428 → Oom.Miss true q430 → Oom.Miss true q214 → Oom.Miss true q517 → Oom.Miss false q257 → Oom.Miss true q216 → False)
                                 (q518 : Oom.Miss false q257 → Oom.Miss false q520 → Oom.Miss false q522 → Oom.Miss true q524 → Oom.Miss true q526 → Oom.Miss true q528 → Oom.Miss true q530 → Oom.Miss true q533 → Oom.Miss true q536 → Oom.Miss true q538 → False)
                                 (q539 : Oom.Miss true q148) (q540 : Oom.Miss true q210) (q541 : Oom.Miss true q212) (q542 : Oom.Miss true q150) (q543 : Oom.Miss true q152) (q544 : Oom.Miss true q428) (q545 : Oom.Miss true q430)
                                 (q546 : Oom.Miss true q214) (q547 : Oom.Miss false q257) (q548 : Oom.Miss true q216) => have q551 := (fun (q549 : Oom.Miss true q517) => q515 q539 q540 q541 q542 q543 q544 q545 q546 q549 q547 q548 :);
                                 have q562 := (Oom.weaken true true (Int.negSucc 103) (Int.negSucc 76) q427 rfl q544 :); have q567 := (Oom.weaken true true (Int.negSucc 117) (Int.negSucc 90) q429 rfl q545 :);
                                 have q571 := (Oom.weaken true true (Int.negSucc 110) (Int.negSucc 83) q209 rfl q540 :); have q575 := (Oom.weaken true true (Int.negSucc 117) (Int.negSucc 90) q211 rfl q541 :);
                                 have q579 := (Oom.weaken true true (Int.negSucc 121) (Int.negSucc 94) q149 rfl q542 :); have q583 := (Oom.weaken true true (Int.negSucc 103) (Int.negSucc 76) q151 rfl q543 :);
                                 have q587 := (Oom.weaken true true (Int.negSucc 117) (Int.negSucc 90) q213 rfl q546 :); have q590 := (fun (q552 : Oom.Holds true q517) => have q555 := (Oom.fuse_pos _ _ _ _ _ _ q554 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q548 q552 :); have q558 := (Oom.fuse_pos _ _ _ _ _ _ q557 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q539 q552 :);
                                 have q563 := (Oom.fuse_pos _ _ _ _ _ _ q561 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q562 q552 :); have q568 := (Oom.fuse_pos _ _ _ _ _ _ q566 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q567 q552 :); have q572 := (Oom.fuse_pos _ _ _ _ _ _ q570 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q571 q552 :);
                                 have q576 := (Oom.fuse_pos _ _ _ _ _ _ q574 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q575 q552 :); have q580 := (Oom.fuse_pos _ _ _ _ _ _ q578 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q579 q552 :); have q584 := (Oom.fuse_pos _ _ _ _ _ _ q582 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q583 q552 :);
                                 have q588 := (Oom.fuse_pos _ _ _ _ _ _ q586 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q587 q552 :); (q518 q547 q555 q558 q572 q576 q580 q584 q563 q568 q588 :) :);
                                 (Oom.pivot _ _ q551 q590 :)
                               let q593 := Oom.dot (Int.negSucc 94) Oom.dotU q147
                               let q594 := Oom.L (width α)
                               let q595 := Oom.dot (Int.negSucc 90) Oom.dotU (Oom.dot (Int.ofNat 1) q594 q215)
                               let q597 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q594 Oom.dotZ)
                               let q598 := Oom.dot (Int.negSucc 0) q594 q256
                               let q599 := Oom.dot (Int.negSucc 0) Oom.dotU q598
                               let q600 := Oom.dot (Int.negSucc 0) q594 q144
                               let q601 := Oom.dot (Int.negSucc 0) q594 q91
                               let q602 := Oom.dot (Int.negSucc 0) q594 q334
                               let q603 := Oom.dot (Int.negSucc 0) q594 q442
                               let q604 := Oom.dot (Int.negSucc 0) q594 q531
                               let q605 := Oom.dot (Int.negSucc 0) q594 q534
                               let q606 := Oom.dot (Int.negSucc 0) q594 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                               let q607 := Oom.dot (Int.ofNat 1) (Oom.L k) Oom.dotZ
                               let q608 := Oom.dot (Int.negSucc 0) q594 q607
                               have q625 := Oom.fuse_cancel _ _ _ _ _ _ q469 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q626 := Oom.fuse_both _ _ _ _ _ _ q625 Oom.dotU (Int.negSucc 0) (Int.negSucc 90) (Int.negSucc 91) rfl
                               have q628 := Oom.fuse_cancel _ _ _ _ _ _ q473 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q629 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.negSucc 0) (Int.negSucc 90) (Int.negSucc 91) rfl
                               have q632 := Oom.fuse_left _ _ _ _ _ _ q469 (Oom.L k) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q633 := Oom.fuse_cancel _ _ _ _ _ _ q632 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q634 := Oom.fuse_both _ _ _ _ _ _ q633 Oom.dotU (Int.negSucc 26) (Int.negSucc 90) (Int.negSucc 117) (@Eq.refl ℤ (Int.negSucc 117))
                               have q637 := Oom.fuse_cancel _ _ _ _ _ _ q478 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q638 := Oom.fuse_both _ _ _ _ _ _ q637 Oom.dotU (Int.negSucc 19) (Int.negSucc 90) (Int.negSucc 110) rfl
                               have q641 := Oom.fuse_cancel _ _ _ _ _ _ q485 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q642 := Oom.fuse_both _ _ _ _ _ _ q641 Oom.dotU (Int.negSucc 26) (Int.negSucc 90) (Int.negSucc 117) (@Eq.refl ℤ (Int.negSucc 117))
                               have q645 := Oom.fuse_cancel _ _ _ _ _ _ q491 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q646 := Oom.fuse_both _ _ _ _ _ _ q645 Oom.dotU (Int.negSucc 30) (Int.negSucc 90) (Int.negSucc 121) rfl
                               have q649 := Oom.fuse_cancel _ _ _ _ _ _ q499 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q650 := Oom.fuse_both _ _ _ _ _ _ q649 Oom.dotU (Int.negSucc 12) (Int.negSucc 90) (Int.negSucc 103) rfl
                               have q653 := Oom.fuse_cancel _ _ _ _ _ _ q559 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q654 := Oom.fuse_both _ _ _ _ _ _ q653 Oom.dotU (Int.negSucc 12) (Int.negSucc 90) (Int.negSucc 103) rfl
                               have q657 := Oom.fuse_cancel _ _ _ _ _ _ q564 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q658 := Oom.fuse_both _ _ _ _ _ _ q657 Oom.dotU (Int.negSucc 26) (Int.negSucc 90) (Int.negSucc 117) (@Eq.refl ℤ (Int.negSucc 117))
                               have q661 := Oom.fuse_cancel _ _ _ _ _ _ q507 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q662 := Oom.fuse_both _ _ _ _ _ _ q661 Oom.dotU (Int.negSucc 26) (Int.negSucc 90) (Int.negSucc 117) (@Eq.refl ℤ (Int.negSucc 117))
                               have q666 := fun (q592 : Oom.Miss true q593 → Oom.Miss true q210 → Oom.Miss true q212 → Oom.Miss true q150 → Oom.Miss true q152 → Oom.Miss true q428 → Oom.Miss true q430 → Oom.Miss true q214 → Oom.Miss true q517 → Oom.Miss true q595 → False)
                                 (q596 : Oom.Miss false q257 → Oom.Miss false q597 → Oom.Miss false q599 → Oom.Miss true (Oom.dot (Int.negSucc 19) Oom.dotU q600) → Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU q601) → Oom.Miss true
                                 (Oom.dot (Int.negSucc 30) Oom.dotU q602) → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q603) → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q604) → Oom.Miss true (Oom.dot
                                 (Int.negSucc 26) Oom.dotU q605) → Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU q606) → Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU q608) → False) (q609 : Oom.Miss true q148)
                                 (q610 : Oom.Miss true q210) (q611 : Oom.Miss true q212) (q612 : Oom.Miss true q150) (q613 : Oom.Miss true q152) (q614 : Oom.Miss true q428) (q615 : Oom.Miss true q430) (q616 : Oom.Miss true q214)
                                 (q617 : Oom.Miss true q517) (q618 : Oom.Miss false q257) (q619 : Oom.Miss true q216) => have q621 := (Oom.weaken true true (Int.negSucc 94) (Int.negSucc 91) q147 rfl q609 :); have q623 := (fun
                                 (q620 : Oom.Miss true q595) => q592 q621 q610 q611 q612 q613 q614 q615 q616 q617 q620 :); have q631 := (Oom.weaken true true (Int.negSucc 117) (Int.negSucc 90) q516 rfl q617 :);
                                 have q636 := (Oom.weaken true true (Int.negSucc 110) (Int.negSucc 83) q209 rfl q610 :); have q640 := (Oom.weaken true true (Int.negSucc 117) (Int.negSucc 90) q211 rfl q611 :);
                                 have q644 := (Oom.weaken true true (Int.negSucc 121) (Int.negSucc 94) q149 rfl q612 :); have q648 := (Oom.weaken true true (Int.negSucc 103) (Int.negSucc 76) q151 rfl q613 :);
                                 have q652 := (Oom.weaken true true (Int.negSucc 103) (Int.negSucc 76) q427 rfl q614 :); have q656 := (Oom.weaken true true (Int.negSucc 117) (Int.negSucc 90) q429 rfl q615 :);
                                 have q660 := (Oom.weaken true true (Int.negSucc 117) (Int.negSucc 90) q213 rfl q616 :); have q665 := (fun (q624 : Oom.Holds true q595) => have q627 := (Oom.fuse_pos _ _ _ _ _ _ q626 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q619 q624 :); have q630 := (Oom.fuse_pos _ _ _ _ _ _ q629 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q609 q624 :);
                                 have q635 := (Oom.fuse_pos _ _ _ _ _ _ q634 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q631 q624 :); have q639 := (Oom.fuse_pos _ _ _ _ _ _ q638 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q636 q624 :); have q643 := (Oom.fuse_pos _ _ _ _ _ _ q642 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q640 q624 :);
                                 have q647 := (Oom.fuse_pos _ _ _ _ _ _ q646 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q644 q624 :); have q651 := (Oom.fuse_pos _ _ _ _ _ _ q650 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q648 q624 :); have q655 := (Oom.fuse_pos _ _ _ _ _ _ q654 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q652 q624 :);
                                 have q659 := (Oom.fuse_pos _ _ _ _ _ _ q658 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q656 q624 :); have q663 := (Oom.fuse_pos _ _ _ _ _ _ q662 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q660 q624 :); (q596 q618 q627 q630 q639 q643 q647 q651 q655 q659 q663 q635 :) :); (Oom.pivot _ _ q623 q665 :)
                               let q668 := Oom.L q5
                               let q669 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q668 q607)
                               have q683 := Oom.fuse_left _ _ _ _ _ _ q266 q143 (Int.negSucc 2) (Int.negSucc 2) rfl
                               have q684 := Oom.fuse_left _ _ _ _ _ _ q683 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q685 := Oom.fuse_right _ _ _ _ _ _ q684 (Oom.L k) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q686 := Oom.fuse_cancel _ _ _ _ _ _ q685 q668 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q687 := Oom.fuse_both _ _ _ _ _ _ q686 Oom.dotU (Int.negSucc 90) (Int.ofNat 0) (Int.negSucc 90) rfl
                               have q692 := fun (q667 : Oom.Miss false q669 → False)
                                 (q670 : Oom.Miss true q593 → Oom.Miss true q210 → Oom.Miss true q212 → Oom.Miss true q150 → Oom.Miss true q152 → Oom.Miss true q428 → Oom.Miss true q430 → Oom.Miss true q214 → Oom.Miss true (Oom.dot
                                 (Int.negSucc 90) Oom.dotU (Oom.dot (Int.ofNat 1) q668 q215)) → Oom.Miss true q595 → False) (q671 : Oom.Miss true q593) (q672 : Oom.Miss true q210) (q673 : Oom.Miss true q212) (q674 : Oom.Miss true q150)
                                 (q675 : Oom.Miss true q152) (q676 : Oom.Miss true q428) (q677 : Oom.Miss true q430) (q678 : Oom.Miss true q214) (q679 : Oom.Miss true q517) (q680 : Oom.Miss true q595) => have q690 := (fun
                                 (q682 : Oom.Holds false q669) => have q688 := (Oom.fuse_pos _ _ _ _ _ _ q687 rfl rfl rfl true _ q679 q682 :); (q670 q671 q672 q673 q674 q675 q676 q677 q678 q688 q680 :) :);
                                 (Oom.pivot _ _ (fun (q681 : Oom.Miss false q669) => q667 q681) q690 :)
                               have q693 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
                               have q694 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                               have q695 := Oom.fuse_left _ _ _ _ _ _ q196 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q696 := Oom.fuse_cancel _ _ _ _ _ _ q695 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q697 := Oom.fuse_both _ _ _ _ _ _ q696 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q698 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q699 := Oom.fuse_both _ _ _ _ _ _ q698 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                               have q700 := Oom.fuse_pos _ _ _ _ _ _ q699 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                               have q701 := Oom.fuse_neg _ _ _ _ _ _ q697 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q700
                               have q702 := Oom.fuse_both _ _ _ _ _ _ q698 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q703 := Oom.fuse_pos _ _ _ _ _ _ q702 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                               have q704 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q703
                               have q705 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q694) q701 q704
                               have q706 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q707 := Oom.fuse_both _ _ _ _ _ _ q706 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q708 := Oom.fuse_pos _ _ _ _ _ _ q707 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q705)
                               have q709 := Oom.FM.Forward.constImp (Oom.Miss false q669) _ q708
                               have q710 := Oom.FM.Forward.lift2 (Oom.Miss false q669) _ _ (And.right q693) (@Oom.FM.Forward.trivialImp _) q709
                               let q712 := Oom.L q6
                               let q713 := Oom.dot (Int.negSucc 91) Oom.dotU (Oom.dot (Int.ofNat 1) q712 q215)
                               have q729 := Oom.fuse_left _ _ _ _ _ _ q469 q668 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q730 := Oom.fuse_cancel _ _ _ _ _ _ q729 q712 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q731 := Oom.fuse_both _ _ _ _ _ _ q730 Oom.dotU (Int.ofNat 1) (Int.negSucc 91) (Int.negSucc 90) (@Eq.refl ℤ (Int.negSucc 90))
                               have q733 := Oom.fuse_left _ _ _ _ _ _ q469 q594 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q734 := Oom.fuse_cancel _ _ _ _ _ _ q733 q712 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q735 := Oom.fuse_both _ _ _ _ _ _ q734 Oom.dotU (Int.ofNat 1) (Int.negSucc 91) (Int.negSucc 90) (@Eq.refl ℤ (Int.negSucc 90))
                               have q738 := fun (q711 : Oom.Miss true q593 → Oom.Miss true q210 → Oom.Miss true q212 → Oom.Miss true q713 → Oom.Miss true q150 → Oom.Miss true q152 → Oom.Miss true q428 → Oom.Miss true q430 → Oom.Miss true q214 → False)
                                 (q714 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q712 (Oom.dot (Int.ofNat 1) q668 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q712
                                 (Oom.dot (Int.ofNat 1) q594 Oom.dotZ))) → False) (q715 : Oom.Miss true q593) (q716 : Oom.Miss true q210) (q717 : Oom.Miss true q212) (q718 : Oom.Miss true q150) (q719 : Oom.Miss true q152)
                                 (q720 : Oom.Miss true q428) (q721 : Oom.Miss true q430) (q722 : Oom.Miss true q214) (q723 : Oom.Miss true (Oom.dot (Int.negSucc 90) Oom.dotU (Oom.dot (Int.ofNat 1) q668 q215))) (q724 : Oom.Miss true q595) =>
                                 have q727 := (fun (q725 : Oom.Miss true q713) => q711 q715 q716 q717 q725 q718 q719 q720 q721 q722 :); have q737 := (fun (q728 : Oom.Holds true q713) => have q732 := (Oom.fuse_pos _ _ _ _ _ _ q731
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q723 q728 :); have q736 := (Oom.fuse_pos _ _ _ _ _ _ q735 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) false _ q724 q728 :); (q714 q732 q736 :) :); (Oom.pivot _ _ q727 q737 :)
                               let q740 := Oom.L (width β + 1)
                               let q741 := Oom.dot (Int.negSucc 91) Oom.dotU (Oom.dot (Int.ofNat 1) q740 q215)
                               have q757 := fun (q739 : Oom.Miss true q593 → Oom.Miss true q210 → Oom.Miss true q741 → Oom.Miss true q212 → Oom.Miss true q713 → Oom.Miss true q150 → Oom.Miss true q152 → Oom.Miss true q428 → False)
                                 (q742 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q740 q534)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q740 (Oom.dot (Int.ofNat 1)
                                 (Oom.L 1) Oom.dotZ))) → False) (q743 : Oom.Miss true q593) (q744 : Oom.Miss true q210) (q745 : Oom.Miss true q212) (q746 : Oom.Miss true q713) (q747 : Oom.Miss true q150) (q748 : Oom.Miss true q152)
                                 (q749 : Oom.Miss true q428) (q750 : Oom.Miss true q430) (q751 : Oom.Miss true q214) => have q753 := (fun (q752 : Oom.Miss true q741) => q739 q743 q744 q752 q745 q746 q747 q748 q749 :); have q756 := (fun
                                 (q754 : Oom.Holds true q741) => q742 (@Oom.fuse_pos _ _ _ _ q741 q430 (@Oom.fuse_both _ _ _ _ _ q429 (@Oom.fuse_cancel _ _ _ q534 q215 q429 q564 q740 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                                 (Int.negSucc 90))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q750 q754) (@Oom.fuse_pos _ _ _ _ q741 q214 (@Oom.fuse_both _ _ _ _ _ q213
                                 (@Oom.fuse_cancel _ _ _ _ q215 q213 q507 q740 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 90))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q751 q754) :);
                                 (Oom.pivot _ _ q753 q756 :)
                               let q759 := Oom.L (width (Option β))
                               let q760 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q759 (Oom.dot (Int.ofNat 1) q740 Oom.dotZ))
                               let q762 := Oom.dot (Int.negSucc 91) Oom.dotU (Oom.dot (Int.ofNat 1) q759 q215)
                               have q773 := Oom.fuse_right _ _ _ _ _ _ q684 q740 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q774 := Oom.fuse_cancel _ _ _ _ _ _ q773 q759 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q775 := Oom.fuse_both _ _ _ _ _ _ q774 Oom.dotU (Int.negSucc 91) (Int.ofNat 0) (Int.negSucc 91) (@Eq.refl ℤ (Int.negSucc 91))
                               have q779 := fun (q758 : Oom.Miss false q760 → False)
                                 (q761 : Oom.Miss true q593 → Oom.Miss true q210 → Oom.Miss true q762 → Oom.Miss true q212 → Oom.Miss true q713 → Oom.Miss true q150 → Oom.Miss true q152 → Oom.Miss true q428 → False)
                                 (q763 : Oom.Miss true q593) (q764 : Oom.Miss true q210) (q765 : Oom.Miss true q741) (q766 : Oom.Miss true q212) (q767 : Oom.Miss true q713) (q768 : Oom.Miss true q150) (q769 : Oom.Miss true q152)
                                 (q770 : Oom.Miss true q428) => have q777 := (fun (q772 : Oom.Holds false q760) => have q776 := (Oom.fuse_pos _ _ _ _ _ _ q775 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) true _ q765 q772 :); (q761 q763 q764 q776 q766 q767 q768 q769 q770 :) :); (Oom.pivot _ _ (fun (q771 : Oom.Miss false q760) => q758 q771) q777 :)
                               have q780 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_option _ _ qi3))
                               let q782 := Oom.L q7
                               let q783 := Oom.dot (Int.negSucc 92) Oom.dotU (Oom.dot (Int.ofNat 1) q782 q215)
                               have q797 := Oom.fuse_left _ _ _ _ _ _ q469 q712 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q798 := Oom.fuse_cancel _ _ _ _ _ _ q797 q782 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q799 := Oom.fuse_both _ _ _ _ _ _ q798 Oom.dotU (Int.ofNat 1) (Int.negSucc 92) (Int.negSucc 91) (@Eq.refl ℤ (Int.negSucc 91))
                               have q801 := Oom.fuse_left _ _ _ _ _ _ q469 q759 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q802 := Oom.fuse_cancel _ _ _ _ _ _ q801 q782 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q803 := Oom.fuse_both _ _ _ _ _ _ q802 Oom.dotU (Int.ofNat 1) (Int.negSucc 92) (Int.negSucc 91) (@Eq.refl ℤ (Int.negSucc 91))
                               have q806 := fun (q781 : Oom.Miss true q593 → Oom.Miss true q210 → Oom.Miss true q762 → Oom.Miss true q212 → Oom.Miss true q713 → Oom.Miss true q150 → Oom.Miss true q152 → Oom.Miss true q428 → Oom.Miss true q783 → False)
                                 (q784 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q782 (Oom.dot (Int.ofNat 1) q712 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q782
                                 (Oom.dot (Int.ofNat 1) q759 Oom.dotZ))) → False) (q785 : Oom.Miss true q593) (q786 : Oom.Miss true q210) (q787 : Oom.Miss true q762) (q788 : Oom.Miss true q212) (q789 : Oom.Miss true q713)
                                 (q790 : Oom.Miss true q150) (q791 : Oom.Miss true q152) (q792 : Oom.Miss true q428) => have q795 := (fun (q793 : Oom.Miss true q783) => q781 q785 q786 q787 q788 q789 q790 q791 q792 q793 :); have q805 := (fun
                                 (q796 : Oom.Holds true q783) => have q800 := (Oom.fuse_pos _ _ _ _ _ _ q799 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q789 q796 :); have q804 := (Oom.fuse_pos _ _ _ _ _ _ q803
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q787 q796 :); (q784 q800 q804 :) :); (Oom.pivot _ _ q795 q805 :)
                               let q808 := q17 + q7
                               let q809 := Oom.L q808
                               let q810 := Oom.dot (Int.negSucc 93) Oom.dotU (Oom.dot (Int.ofNat 1) q809 q215)
                               have q825 := Oom.fuse_left _ _ _ _ _ _ q469 q782 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q826 := Oom.fuse_cancel _ _ _ _ _ _ q825 q809 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q827 := Oom.fuse_both _ _ _ _ _ _ q826 Oom.dotU (Int.ofNat 1) (Int.negSucc 93) (Int.negSucc 92) (@Eq.refl ℤ (Int.negSucc 92))
                               have q830 := Oom.fuse_cancel _ _ _ _ _ _ q478 q809 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q831 := Oom.fuse_both _ _ _ _ _ _ q830 Oom.dotU (Int.ofNat 1) (Int.negSucc 93) (Int.negSucc 92) rfl
                               have q834 := fun (q807 : Oom.Miss true q593 → Oom.Miss true q210 → Oom.Miss true q762 → Oom.Miss true q212 → Oom.Miss true q713 → Oom.Miss true q150 → Oom.Miss true q152 → Oom.Miss true q428 → Oom.Miss true q810 → False)
                                 (q811 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q809 q144)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q809 (Oom.dot
                                 (Int.ofNat 1) q782 Oom.dotZ))) → False) (q812 : Oom.Miss true q593) (q813 : Oom.Miss true q210) (q814 : Oom.Miss true q762) (q815 : Oom.Miss true q212) (q816 : Oom.Miss true q713) (q817 : Oom.Miss true q150)
                                 (q818 : Oom.Miss true q152) (q819 : Oom.Miss true q428) (q820 : Oom.Miss true q783) => have q823 := (fun (q821 : Oom.Miss true q810) => q807 q812 q813 q814 q815 q816 q817 q818 q819 q821 :);
                                 have q829 := (Oom.weaken true true (Int.negSucc 92) (Int.negSucc 83) q209 rfl q813 :); have q833 := (fun (q824 : Oom.Holds true q810) => have q828 := (Oom.fuse_pos _ _ _ _ _ _ q827 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q820 q824 :); have q832 := (Oom.fuse_pos _ _ _ _ _ _ q831 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q829 q824 :);
                                 (q811 q832 q828 :) :); (Oom.pivot _ _ q823 q833 :)
                               let q836 := Oom.L (q205 * q808)
                               let q837 := Oom.dot (Int.negSucc 93) Oom.dotU (Oom.dot (Int.ofNat 1) q836 q147)
                               let q839 := Oom.dot (Int.ofNat 1) q206 Oom.dotZ
                               have q853 := Oom.fuse_left _ _ _ _ _ _ q468 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q854 := Oom.fuse_left _ _ _ _ _ _ q853 q809 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q855 := Oom.fuse_cancel _ _ _ _ _ _ q854 q836 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q856 := Oom.fuse_both _ _ _ _ _ _ q855 Oom.dotU (Int.ofNat 0) (Int.negSucc 93) (Int.negSucc 93) (@Eq.refl ℤ (Int.negSucc 93))
                               have q860 := fun (q835 : Oom.Miss true q593 → Oom.Miss true q210 → Oom.Miss true q762 → Oom.Miss true q212 → Oom.Miss true q713 → Oom.Miss true q837 → Oom.Miss true q150 → Oom.Miss true q152 → Oom.Miss true q428 → False)
                                 (q838 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q836 (Oom.dot (Int.ofNat 1) q809 q839))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q836 Oom.dotZ)) → False) (q840 : Oom.Miss true q593) (q841 : Oom.Miss true q210) (q842 : Oom.Miss true q762) (q843 : Oom.Miss true q212) (q844 : Oom.Miss true q713)
                                 (q845 : Oom.Miss true q150) (q846 : Oom.Miss true q152) (q847 : Oom.Miss true q428) (q848 : Oom.Miss true q810) => have q851 := (fun (q849 : Oom.Miss true q837) =>
                                 q835 q840 q841 q842 q843 q844 q849 q845 q846 q847 :); have q859 := (fun (q852 : Oom.Holds true q837) => have q857 := (Oom.fuse_pos _ _ _ _ _ _ q856 rfl rfl rfl false _ q848 q852 :); (q838 q857
                                 (@Oom.fuse_pos _ _ _ _ q837 q593 (@Oom.fuse_both _ _ _ _ _ q147 (@Oom.fuse_cancel _ _ _ _ q147 q147 q468 q836 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) _ _ q840 q852) :) :); (Oom.pivot _ _ q851 q859 :)
                               let q862 := Oom.L q9
                               let q863 := Oom.dot (Int.ofNat 1) q836 Oom.dotZ
                               let q864 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q862 q863)
                               let q866 := Oom.dot (Int.negSucc 93) Oom.dotU (Oom.dot (Int.ofNat 1) q862 q147)
                               have q878 := Oom.fuse_right _ _ _ _ _ _ q683 q836 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q879 := Oom.fuse_cancel _ _ _ _ _ _ q878 q862 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q880 := Oom.fuse_both _ _ _ _ _ _ q879 Oom.dotU (Int.negSucc 93) (Int.ofNat 0) (Int.negSucc 93) (@Eq.refl ℤ (Int.negSucc 93))
                               have q885 := fun (q861 : Oom.Miss false q864 → False)
                                 (q865 : Oom.Miss true q593 → Oom.Miss true q210 → Oom.Miss true q762 → Oom.Miss true q212 → Oom.Miss true q713 → Oom.Miss true q866 → Oom.Miss true q150 → Oom.Miss true q152 → Oom.Miss true q428 → False)
                                 (q867 : Oom.Miss true q593) (q868 : Oom.Miss true q210) (q869 : Oom.Miss true q762) (q870 : Oom.Miss true q212) (q871 : Oom.Miss true q713) (q872 : Oom.Miss true q837) (q873 : Oom.Miss true q150)
                                 (q874 : Oom.Miss true q152) (q875 : Oom.Miss true q428) => have q883 := (fun (q877 : Oom.Holds false q864) => have q881 := (Oom.fuse_pos _ _ _ _ _ _ q880 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) true _ q872 q877 :); (q865 q867 q868 q869 q870 q871 q881 q873 q874 q875 :) :); (Oom.pivot _ _ (fun (q876 : Oom.Miss false q864) => q861 q876) q883 :)
                               have q886 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
                               have q887 := Oom.fuse_right _ _ _ _ _ _ q196 q836 (Int.ofNat 1) (Int.negSucc 0) rfl
                               let q888 := Oom.L q8
                               have q889 := Oom.fuse_left _ _ _ _ _ _ q887 q888 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q890 := Oom.fuse_cancel _ _ _ _ _ _ q889 q862 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q891 := Oom.fuse_both _ _ _ _ _ _ q890 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q892 := Oom.fuse_cancel _ _ _ _ _ _ q49 q836 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q893 := Oom.fuse_cancel _ _ _ _ _ _ q892 q888 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q894 := Oom.fuse_both _ _ _ _ _ _ q893 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q895 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q888 q863)) (@Oom.Laws.L_leRow q8 _ (@Oom.eq_le q8 _ rfl))
                               have q896 := Oom.fuse_pos _ _ _ _ _ _ q894 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q895
                               have q897 := Oom.fuse_neg _ _ _ _ _ _ q891 rfl rfl rfl false false q896
                               have q898 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q862 (Oom.dot (Int.ofNat 1) q888 Oom.dotZ)))) _ _ (And.right q886) q897
                                 (@Oom.FM.Forward.constImp _ _ q708)
                               have q913 := Oom.fuse_left _ _ _ _ _ _ q496 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q914 := Oom.fuse_left _ _ _ _ _ _ q913 q143 (Int.negSucc 2) (Int.negSucc 2) rfl
                               have q915 := Oom.fuse_cancel _ _ _ _ _ _ q914 (Oom.L 65536) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q916 := Oom.fuse_both _ _ _ _ _ _ q915 Oom.dotU (Int.negSucc 92) (Int.ofNat 16) (Int.negSucc 76) rfl
                               have q918 := Oom.fuse_left _ _ _ _ _ _ q346 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q919 := Oom.fuse_left _ _ _ _ _ _ q918 q143 (Int.negSucc 2) (Int.negSucc 2) rfl
                               have q920 := Oom.fuse_left _ _ _ _ _ _ q919 q426 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q921 := Oom.fuse_cancel _ _ _ _ _ _ q920 (Oom.L 65536) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q922 := Oom.fuse_both _ _ _ _ _ _ q921 Oom.dotU (Int.negSucc 92) (Int.ofNat 16) (Int.negSucc 76) rfl
                               have q926 := fun (q899 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ)) → False)
                                 (q900 : Oom.Miss true q593 → Oom.Miss true q210 → Oom.Miss true q762 → Oom.Miss true q212 → Oom.Miss true q713 → Oom.Miss true q866 → Oom.Miss true q150 → Oom.Miss true (Oom.dot (Int.negSucc 92) Oom.dotU
                                 (Oom.dot (Int.ofNat 1) (Oom.L 65536) q151)) → Oom.Miss true (Oom.dot (Int.negSucc 92) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) q427)) → False) (q901 : Oom.Miss true q593) (q902 : Oom.Miss true q210)
                                 (q903 : Oom.Miss true q762) (q904 : Oom.Miss true q212) (q905 : Oom.Miss true q713) (q906 : Oom.Miss true q866) (q907 : Oom.Miss true q150) (q908 : Oom.Miss true q152) (q909 : Oom.Miss true q428) =>
                                 have q911 := (fun (q910 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ))) => q899 q910 :); have q925 := (fun (q912 : Oom.Holds false (Oom.dot
                                 (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ))) => have q917 := (Oom.fuse_pos _ _ _ _ _ _ q916 rfl rfl rfl true _ q908 q912 :);
                                 have q923 := (Oom.fuse_pos _ _ _ _ _ _ q922 rfl rfl rfl true _ q909 q912 :); (q900 q901 q902 q903 q904 q905 q906 q907 q917 q923 :) :); (Oom.pivot _ _ q911 q925 :)
                               have q927 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 65536) 16 (@Eq.refl Bool true)
                               let q929 := Oom.L q10
                               let q930 := Oom.dot (Int.negSucc 93) Oom.dotU (Oom.dot (Int.ofNat 1) q929 (Oom.dot (Int.ofNat 1) (Oom.L 65536) q149))
                               have q944 := Oom.fuse_right _ _ _ _ _ _ q50 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q945 := Oom.fuse_right _ _ _ _ _ _ q944 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q946 := Oom.fuse_right _ _ _ _ _ _ q945 q143 (Int.negSucc 2) (Int.negSucc 2) rfl
                               have q947 := Oom.fuse_right _ _ _ _ _ _ q946 (Oom.L 65536) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q948 := Oom.fuse_cancel _ _ _ _ _ _ q947 q929 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q949 := Oom.fuse_both _ _ _ _ _ _ q948 Oom.dotU (Int.ofNat 1) (Int.negSucc 93) (Int.negSucc 92) rfl
                               have q951 := Oom.fuse_right _ _ _ _ _ _ q49 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q952 := Oom.fuse_right _ _ _ _ _ _ q951 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q953 := Oom.fuse_right _ _ _ _ _ _ q952 q143 (Int.negSucc 2) (Int.negSucc 2) rfl
                               have q954 := Oom.fuse_left _ _ _ _ _ _ q953 q426 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q955 := Oom.fuse_right _ _ _ _ _ _ q954 (Oom.L 65536) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q956 := Oom.fuse_cancel _ _ _ _ _ _ q955 q929 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q957 := Oom.fuse_both _ _ _ _ _ _ q956 Oom.dotU (Int.ofNat 1) (Int.negSucc 93) (Int.negSucc 92) rfl
                               have q960 := fun (q928 : Oom.Miss true q593 → Oom.Miss true q210 → Oom.Miss true q762 → Oom.Miss true q212 → Oom.Miss true q713 → Oom.Miss true q866 → Oom.Miss true q930 → Oom.Miss true q150 → False)
                                 (q931 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q929 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q929 q534)) → False) (q932 : Oom.Miss true q593) (q933 : Oom.Miss true q210) (q934 : Oom.Miss true q762) (q935 : Oom.Miss true q212) (q936 : Oom.Miss true q713) (q937 : Oom.Miss true q866)
                                 (q938 : Oom.Miss true q150) (q939 : Oom.Miss true (Oom.dot (Int.negSucc 92) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) q151))) (q940 : Oom.Miss true (Oom.dot (Int.negSucc 92) Oom.dotU (Oom.dot
                                 (Int.ofNat 1) (Oom.L 65536) q427))) => have q942 := (fun (q941 : Oom.Miss true q930) => q928 q932 q933 q934 q935 q936 q937 q941 q938 :); have q959 := (fun (q943 : Oom.Holds true q930) =>
                                 have q950 := (Oom.fuse_pos _ _ _ _ _ _ q949 rfl rfl rfl false _ q939 q943 :); have q958 := (Oom.fuse_pos _ _ _ _ _ _ q957 rfl rfl rfl false _ q940 q943 :); (q931 q950 q958 :) :); (Oom.pivot _ _ q942 q959 :)
                               let q962 := Oom.L (65536 * q10)
                               let q963 := Oom.dot (Int.negSucc 93) Oom.dotU (Oom.dot (Int.ofNat 1) q962 q149)
                               have q976 := Oom.fuse_left _ _ _ _ _ _ q953 (Oom.L 65536) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q977 := Oom.fuse_left _ _ _ _ _ _ q976 q929 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q978 := Oom.fuse_cancel _ _ _ _ _ _ q977 q962 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q979 := Oom.fuse_both _ _ _ _ _ _ q978 Oom.dotU (Int.ofNat 0) (Int.negSucc 93) (Int.negSucc 93) (@Eq.refl ℤ (Int.negSucc 93))
                               have q983 := fun (q961 : Oom.Miss true q593 → Oom.Miss true q210 → Oom.Miss true q762 → Oom.Miss true q212 → Oom.Miss true q713 → Oom.Miss true q866 → Oom.Miss true q963 → False) (q964 : Oom.Miss false
                                 (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q962 (Oom.dot (Int.ofNat 1) q929 (Oom.dot (Int.ofNat 1) (Oom.L 65536) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q962 Oom.dotZ)) → False) (q965 : Oom.Miss true q593) (q966 : Oom.Miss true q210) (q967 : Oom.Miss true q762) (q968 : Oom.Miss true q212) (q969 : Oom.Miss true q713)
                                 (q970 : Oom.Miss true q866) (q971 : Oom.Miss true q930) (q972 : Oom.Miss true q150) => have q974 := (fun (q973 : Oom.Miss true q963) => q961 q965 q966 q967 q968 q969 q970 q973 :); have q982 := (fun
                                 (q975 : Oom.Holds true q963) => have q980 := (Oom.fuse_pos _ _ _ _ _ _ q979 rfl rfl rfl false _ q971 q975 :); (q964 q980 (@Oom.fuse_pos _ _ _ _ q963 q150 (@Oom.fuse_both _ _ _ _ _ q149
                                 (@Oom.fuse_cancel _ _ _ _ q149 q149 q953 q962 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q972 q975) :) :); (Oom.pivot _ _ q974 q982 :)
                               let q985 := Oom.L q11
                               let q986 := Oom.dot (Int.negSucc 93) Oom.dotU (Oom.dot (Int.ofNat 1) q985 q147)
                               have q998 := Oom.fuse_left _ _ _ _ _ _ q490 q962 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q999 := Oom.fuse_cancel _ _ _ _ _ _ q998 q985 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1000 := Oom.fuse_both _ _ _ _ _ _ q999 Oom.dotU (Int.ofNat 0) (Int.negSucc 93) (Int.negSucc 93) (@Eq.refl ℤ (Int.negSucc 93))
                               have q1004 := fun (q984 : Oom.Miss true q593 → Oom.Miss true q210 → Oom.Miss true q762 → Oom.Miss true q212 → Oom.Miss true q713 → Oom.Miss true q866 → Oom.Miss true q986 → False) (q987 : Oom.Miss false
                                 (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q985 (Oom.dot (Int.ofNat 1) q962 q39))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q985 Oom.dotZ)) → False)
                                 (q988 : Oom.Miss true q593) (q989 : Oom.Miss true q210) (q990 : Oom.Miss true q762) (q991 : Oom.Miss true q212) (q992 : Oom.Miss true q713) (q993 : Oom.Miss true q866) (q994 : Oom.Miss true q963) =>
                                 have q996 := (fun (q995 : Oom.Miss true q986) => q984 q988 q989 q990 q991 q992 q993 q995 :); have q1003 := (fun (q997 : Oom.Holds true q986) => have q1001 := (Oom.fuse_pos _ _ _ _ _ _ q1000
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q994 q997 :); (q987 q1001 (@Oom.fuse_pos _ _ _ _ q986 q593 (@Oom.fuse_both _ _ _ _ _ q147
                                 (@Oom.fuse_cancel _ _ _ _ q147 q147 q468 q985 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q988 q997) :) :); (Oom.pivot _ _ q996 q1003 :)
                               let q1006 := Oom.L q12
                               let q1007 := Oom.dot (Int.negSucc 94) Oom.dotU (Oom.dot (Int.ofNat 1) q1006 q147)
                               have q1019 := Oom.fuse_left _ _ _ _ _ _ q468 q862 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1020 := Oom.fuse_cancel _ _ _ _ _ _ q1019 q1006 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1021 := Oom.fuse_both _ _ _ _ _ _ q1020 Oom.dotU (Int.ofNat 1) (Int.negSucc 94) (Int.negSucc 93) (@Eq.refl ℤ (Int.negSucc 93))
                               have q1023 := Oom.fuse_left _ _ _ _ _ _ q468 q985 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1024 := Oom.fuse_cancel _ _ _ _ _ _ q1023 q1006 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1025 := Oom.fuse_both _ _ _ _ _ _ q1024 Oom.dotU (Int.ofNat 1) (Int.negSucc 94) (Int.negSucc 93) (@Eq.refl ℤ (Int.negSucc 93))
                               have q1028 := fun (q1005 : Oom.Miss true q1007 → Oom.Miss true q593 → Oom.Miss true q210 → Oom.Miss true q762 → Oom.Miss true q212 → Oom.Miss true q713 → False) (q1008 : Oom.Miss false (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1006 (Oom.dot (Int.ofNat 1) q862 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1006 (Oom.dot
                                 (Int.ofNat 1) q985 Oom.dotZ))) → False) (q1009 : Oom.Miss true q593) (q1010 : Oom.Miss true q210) (q1011 : Oom.Miss true q762) (q1012 : Oom.Miss true q212) (q1013 : Oom.Miss true q713)
                                 (q1014 : Oom.Miss true q866) (q1015 : Oom.Miss true q986) => have q1017 := (fun (q1016 : Oom.Miss true q1007) => q1005 q1016 q1009 q1010 q1011 q1012 q1013 :); have q1027 := (fun
                                 (q1018 : Oom.Holds true q1007) => have q1022 := (Oom.fuse_pos _ _ _ _ _ _ q1021 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1014 q1018 :);
                                 have q1026 := (Oom.fuse_pos _ _ _ _ _ _ q1025 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1015 q1018 :); (q1008 q1022 q1026 :) :); (Oom.pivot _ _ q1017 q1027 :)
                               let q1030 := Oom.L (width (Fin n))
                               let q1031 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1030 q91)
                               let q1033 := Oom.dot (Int.ofNat 1) q1030 q215
                               let q1034 := Oom.dot (Int.negSucc 90) Oom.dotU q1033
                               have q1044 := Oom.fuse_right _ _ _ _ _ _ q266 q90 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1045 := Oom.fuse_left _ _ _ _ _ _ q1044 q143 (Int.negSucc 2) (Int.negSucc 2) rfl
                               have q1046 := Oom.fuse_left _ _ _ _ _ _ q1045 q206 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q1047 := Oom.fuse_cancel _ _ _ _ _ _ q1046 q1030 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1048 := Oom.fuse_both _ _ _ _ _ _ q1047 Oom.dotU (Int.negSucc 90) (Int.ofNat 0) (Int.negSucc 90) rfl
                               have q1051 := fun (q1029 : Oom.Miss false q1031 → False) (q1032 : Oom.Miss true q1007 → Oom.Miss true q593 → Oom.Miss true q210 → Oom.Miss true q762 → Oom.Miss true q1034 → Oom.Miss true q713 → False)
                                 (q1035 : Oom.Miss true q1007) (q1036 : Oom.Miss true q593) (q1037 : Oom.Miss true q210) (q1038 : Oom.Miss true q762) (q1039 : Oom.Miss true q212) (q1040 : Oom.Miss true q713) => have q1042 := (fun
                                 (q1041 : Oom.Miss false q1031) => q1029 q1041 :); have q1050 := (fun (q1043 : Oom.Holds false q1031) => have q1049 := (Oom.fuse_pos _ _ _ _ _ _ q1048 rfl rfl rfl true _ q1039 q1043 :);
                                 (q1032 q1035 q1036 q1037 q1038 q1049 q1040 :) :); (Oom.pivot _ _ q1042 q1050 :)
                               have q1052 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin n))
                               let q1054 := Oom.L q13
                               let q1055 := Oom.dot (Int.negSucc 92) Oom.dotU (Oom.dot (Int.ofNat 1) q1054 q215)
                               have q1067 := Oom.fuse_left _ _ _ _ _ _ q469 q1030 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1068 := Oom.fuse_cancel _ _ _ _ _ _ q1067 q1054 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1069 := Oom.fuse_both _ _ _ _ _ _ q1068 Oom.dotU (Int.ofNat 1) (Int.negSucc 92) (Int.negSucc 91) (@Eq.refl ℤ (Int.negSucc 91))
                               have q1073 := fun (q1053 : Oom.Miss true q1007 → Oom.Miss true q593 → Oom.Miss true q210 → Oom.Miss true q762 → Oom.Miss true q1034 → Oom.Miss true q1055 → False) (q1056 : Oom.Miss false (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1054 (Oom.dot (Int.ofNat 1) q712 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1054 (Oom.dot
                                 (Int.ofNat 1) q1030 Oom.dotZ))) → False) (q1057 : Oom.Miss true q1007) (q1058 : Oom.Miss true q593) (q1059 : Oom.Miss true q210) (q1060 : Oom.Miss true q762) (q1061 : Oom.Miss true q1034)
                                 (q1062 : Oom.Miss true q713) => have q1064 := (fun (q1063 : Oom.Miss true q1055) => q1053 q1057 q1058 q1059 q1060 q1061 q1063 :); have q1066 := (Oom.weaken true true (Int.negSucc 91)
                                 (Int.negSucc 90) q1033 rfl q1061 :); have q1072 := (fun (q1065 : Oom.Holds true q1055) => have q1070 := (Oom.fuse_pos _ _ _ _ _ _ q1069 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) false _ q1066 q1065 :); (q1056 (@Oom.fuse_pos _ _ _ _ q1055 q713 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q215 _ q797 q1054 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                                 (@Eq.refl ℤ (Int.negSucc 91))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1062 q1065) q1070 :) :); (Oom.pivot _ _ q1064 q1072 :)
                               let q1075 := q17 + q13
                               let q1076 := Oom.L q1075
                               let q1077 := Oom.dot (Int.negSucc 93) Oom.dotU (Oom.dot (Int.ofNat 1) q1076 q215)
                               have q1088 := Oom.fuse_left _ _ _ _ _ _ q469 q1054 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1089 := Oom.fuse_cancel _ _ _ _ _ _ q1088 q1076 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1090 := Oom.fuse_both _ _ _ _ _ _ q1089 Oom.dotU (Int.ofNat 1) (Int.negSucc 93) (Int.negSucc 92) (@Eq.refl ℤ (Int.negSucc 92))
                               have q1093 := Oom.fuse_cancel _ _ _ _ _ _ q478 q1076 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1094 := Oom.fuse_both _ _ _ _ _ _ q1093 Oom.dotU (Int.ofNat 1) (Int.negSucc 93) (Int.negSucc 92) rfl
                               have q1097 := fun (q1074 : Oom.Miss true q1007 → Oom.Miss true q593 → Oom.Miss true q210 → Oom.Miss true q762 → Oom.Miss true q1034 → Oom.Miss true q1077 → False) (q1078 : Oom.Miss false (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1076 q144)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1076 (Oom.dot (Int.ofNat 1) q1054 Oom.dotZ))) → False)
                                 (q1079 : Oom.Miss true q1007) (q1080 : Oom.Miss true q593) (q1081 : Oom.Miss true q210) (q1082 : Oom.Miss true q762) (q1083 : Oom.Miss true q1034) (q1084 : Oom.Miss true q1055) => have q1086 := (fun
                                 (q1085 : Oom.Miss true q1077) => q1074 q1079 q1080 q1081 q1082 q1083 q1085 :); have q1092 := (Oom.weaken true true (Int.negSucc 92) (Int.negSucc 83) q209 rfl q1081 :); have q1096 := (fun
                                 (q1087 : Oom.Holds true q1077) => have q1091 := (Oom.fuse_pos _ _ _ _ _ _ q1090 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1084 q1087 :);
                                 have q1095 := (Oom.fuse_pos _ _ _ _ _ _ q1094 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1092 q1087 :); (q1078 q1095 q1091 :) :); (Oom.pivot _ _ q1086 q1096 :)
                               let q1099 := Oom.L (q205 * q1075)
                               let q1100 := Oom.dot (Int.negSucc 93) Oom.dotU (Oom.dot (Int.ofNat 1) q1099 q147)
                               have q1111 := Oom.fuse_left _ _ _ _ _ _ q853 q1076 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1112 := Oom.fuse_cancel _ _ _ _ _ _ q1111 q1099 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1113 := Oom.fuse_both _ _ _ _ _ _ q1112 Oom.dotU (Int.ofNat 0) (Int.negSucc 93) (Int.negSucc 93) (@Eq.refl ℤ (Int.negSucc 93))
                               have q1117 := fun (q1098 : Oom.Miss true q1007 → Oom.Miss true q1100 → Oom.Miss true q593 → Oom.Miss true q210 → Oom.Miss true q762 → Oom.Miss true q1034 → False) (q1101 : Oom.Miss false (Oom.dot
                                 (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1099 (Oom.dot (Int.ofNat 1) q1076 q839))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1099 Oom.dotZ)) → False)
                                 (q1102 : Oom.Miss true q1007) (q1103 : Oom.Miss true q593) (q1104 : Oom.Miss true q210) (q1105 : Oom.Miss true q762) (q1106 : Oom.Miss true q1034) (q1107 : Oom.Miss true q1077) => have q1109 := (fun
                                 (q1108 : Oom.Miss true q1100) => q1098 q1102 q1108 q1103 q1104 q1105 q1106 :); have q1116 := (fun (q1110 : Oom.Holds true q1100) => have q1114 := (Oom.fuse_pos _ _ _ _ _ _ q1113 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1107 q1110 :); (q1101 q1114 (@Oom.fuse_pos _ _ _ _ q1100 q593 (@Oom.fuse_both _ _ _ _ _ q147 (@Oom.fuse_cancel _ _ _ _ q147 q147 q468 q1099 _ _ (@Eq.refl ℤ
                                 (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1103 q1110) :) :); (Oom.pivot _ _ q1109 q1116 :)
                               let q1119 := Oom.L q16
                               let q1120 := Oom.dot (Int.ofNat 1) q1099 Oom.dotZ
                               let q1121 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1119 q1120)
                               let q1123 := Oom.dot (Int.negSucc 93) Oom.dotU (Oom.dot (Int.ofNat 1) q1119 q147)
                               have q1133 := Oom.fuse_right _ _ _ _ _ _ q683 q1099 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1134 := Oom.fuse_cancel _ _ _ _ _ _ q1133 q1119 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1135 := Oom.fuse_both _ _ _ _ _ _ q1134 Oom.dotU (Int.negSucc 93) (Int.ofNat 0) (Int.negSucc 93) (@Eq.refl ℤ (Int.negSucc 93))
                               have q1138 := fun (q1118 : Oom.Miss false q1121 → False) (q1122 : Oom.Miss true q1007 → Oom.Miss true q1123 → Oom.Miss true q593 → Oom.Miss true q210 → Oom.Miss true q762 → Oom.Miss true q1034 → False)
                                 (q1124 : Oom.Miss true q1007) (q1125 : Oom.Miss true q1100) (q1126 : Oom.Miss true q593) (q1127 : Oom.Miss true q210) (q1128 : Oom.Miss true q762) (q1129 : Oom.Miss true q1034) => have q1131 := (fun
                                 (q1130 : Oom.Miss false q1121) => q1118 q1130 :); have q1137 := (fun (q1132 : Oom.Holds false q1121) => have q1136 := (Oom.fuse_pos _ _ _ _ _ _ q1135 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) true _ q1125 q1132 :); (q1122 q1124 q1136 q1126 q1127 q1128 q1129 :) :); (Oom.pivot _ _ q1131 q1137 :)
                               have q1139 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q16))
                               have q1140 := Oom.fuse_right _ _ _ _ _ _ q196 q1099 (Int.ofNat 1) (Int.negSucc 0) rfl
                               let q1141 := Oom.L q15
                               have q1142 := Oom.fuse_left _ _ _ _ _ _ q1140 q1141 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1143 := Oom.fuse_cancel _ _ _ _ _ _ q1142 q1119 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1144 := Oom.fuse_both _ _ _ _ _ _ q1143 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1145 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q15))
                               have q1146 := Oom.fuse_cancel _ _ _ _ _ _ q49 q1099 (Int.negSucc 0) (Int.ofNat 1) rfl
                               let q1147 := Oom.L q14
                               have q1148 := Oom.fuse_cancel _ _ _ _ _ _ q1146 q1147 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1149 := Oom.fuse_both _ _ _ _ _ _ q1148 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1150 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1147 q1120)) (@Oom.Laws.L_leRow q14 _ (@Oom.eq_le q14 _ rfl))
                               have q1151 := Oom.fuse_pos _ _ _ _ _ _ q1149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1150
                               have q1152 := Oom.fuse_left _ _ _ _ _ _ q1140 q1147 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1153 := Oom.fuse_cancel _ _ _ _ _ _ q1152 q1141 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1154 := Oom.fuse_both _ _ _ _ _ _ q1153 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1155 := Oom.fuse_neg _ _ _ _ _ _ q1154 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1151
                               have q1156 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1141 (Oom.dot (Int.ofNat 1) q1147 Oom.dotZ)))) _ _ (And.right q1145) q1155
                                 (@Oom.FM.Forward.constImp _ _ q703)
                               have q1157 := Oom.fuse_cancel _ _ _ _ _ _ q1146 q1141 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1158 := Oom.fuse_both _ _ _ _ _ _ q1157 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1159 := Oom.fuse_pos _ _ _ _ _ _ q1158 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1156)
                               have q1160 := Oom.fuse_neg _ _ _ _ _ _ q1144 rfl rfl rfl false false q1159
                               have q1161 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1119 (Oom.dot (Int.ofNat 1) q1141 Oom.dotZ)))) _ _ (And.left q1139) q1160
                                 (@Oom.FM.Forward.constImp _ _ q703)
                               let q1163 := Oom.L q19
                               let q1164 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q1163 q144)
                               let q1166 := Oom.dot (Int.negSucc 92) Oom.dotU q209
                               have q1177 := Oom.fuse_both _ _ _ _ _ _ q266 q143 (Int.negSucc 2) (Int.ofNat 1) (Int.negSucc 1) rfl
                               have q1178 := Oom.fuse_left _ _ _ _ _ _ q1177 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1179 := Oom.fuse_cancel _ _ _ _ _ _ q1178 q1163 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1180 := Oom.fuse_both _ _ _ _ _ _ q1179 Oom.dotU (Int.negSucc 90) (Int.ofNat 7) (Int.negSucc 83) rfl
                               have q1183 := fun (q1162 : Oom.Miss false q1164 → False) (q1165 : Oom.Miss true q1007 → Oom.Miss true q1123 → Oom.Miss true q593 → Oom.Miss true q1166 → Oom.Miss true q762 → Oom.Miss true (Oom.dot
                                 (Int.negSucc 90) Oom.dotU (Oom.dot (Int.ofNat 1) q1163 q215)) → Oom.Miss true q1034 → False) (q1167 : Oom.Miss true q1007) (q1168 : Oom.Miss true q1123) (q1169 : Oom.Miss true q593)
                                 (q1170 : Oom.Miss true q210) (q1171 : Oom.Miss true q762) (q1172 : Oom.Miss true q1034) => have q1174 := (fun (q1173 : Oom.Miss false q1164) => q1162 q1173 :); have q1176 := (Oom.weaken true true
                                 (Int.negSucc 92) (Int.negSucc 83) q209 rfl q1170 :); have q1182 := (fun (q1175 : Oom.Holds false q1164) => have q1181 := (Oom.fuse_pos _ _ _ _ _ _ q1180 rfl rfl rfl true _ q1170 q1175 :);
                                 (q1165 q1167 q1168 q1169 q1176 q1171 q1181 q1172 :) :); (Oom.pivot _ _ q1174 q1182 :)
                               have q1184 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q19))
                               have q1185 := Oom.fuse_right _ _ _ _ _ _ q196 q143 (Int.ofNat 1) (Int.negSucc 0) rfl
                               let q1186 := Oom.L q18
                               have q1187 := Oom.fuse_left _ _ _ _ _ _ q1185 q1186 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1188 := Oom.fuse_cancel _ _ _ _ _ _ q1187 q1163 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1189 := Oom.fuse_both _ _ _ _ _ _ q1188 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                               have q1190 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q18))
                               have q1191 := Oom.fuse_cancel _ _ _ _ _ _ q196 q143 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1192 := Oom.fuse_left _ _ _ _ _ _ q1191 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1193 := Oom.fuse_cancel _ _ _ _ _ _ q1192 q1186 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1194 := Oom.fuse_both _ _ _ _ _ _ q1193 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                               have q1195 := Oom.fuse_neg _ _ _ _ _ _ q1194 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q49 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                                 (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 128 rfl 7 (@Eq.refl Bool true))))
                               have q1196 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 8)
                               have q1197 := Oom.fuse_cancel _ _ _ _ _ _ q1196 q143 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1198 := Oom.fuse_both _ _ _ _ _ _ q1197 Oom.dotU (Int.negSucc 7) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q1199 := Oom.fuse_pos _ _ _ _ _ _ q1198 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q201)
                               have q1200 := Oom.fuse_cancel _ _ _ _ _ _ q1185 q1186 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1201 := Oom.fuse_both _ _ _ _ _ _ q1200 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 7) rfl
                               have q1202 := Oom.fuse_neg _ _ _ _ _ _ q1201 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1199
                               have q1203 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1186 (Oom.dot (Int.ofNat 1) (Oom.L 128) q144)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                                 (Oom.dot (Int.negSucc 0) q1186 Oom.dotZ))) _ q1190 q1195 q1202
                               have q1204 := Oom.fuse_cancel _ _ _ _ _ _ q49 q143 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1205 := Oom.fuse_cancel _ _ _ _ _ _ q1204 q1186 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1206 := Oom.fuse_both _ _ _ _ _ _ q1205 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                               have q1207 := Oom.fuse_pos _ _ _ _ _ _ q1206 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1203)
                               have q1208 := Oom.fuse_neg _ _ _ _ _ _ q1189 rfl rfl rfl false false q1207
                               have q1209 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1163 (Oom.dot (Int.ofNat 1) q1186 Oom.dotZ)))) _ _ (And.right q1184) q1208
                                 (@Oom.FM.Forward.constImp _ _ q708)
                               let q1211 := Oom.L q20
                               let q1212 := Oom.dot (Int.negSucc 91) Oom.dotU (Oom.dot (Int.ofNat 1) q1211 q215)
                               have q1224 := Oom.fuse_left _ _ _ _ _ _ q469 q1163 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1225 := Oom.fuse_cancel _ _ _ _ _ _ q1224 q1211 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1226 := Oom.fuse_both _ _ _ _ _ _ q1225 Oom.dotU (Int.ofNat 1) (Int.negSucc 91) (Int.negSucc 90) (@Eq.refl ℤ (Int.negSucc 90))
                               have q1230 := fun (q1210 : Oom.Miss true q1007 → Oom.Miss true q1123 → Oom.Miss true q593 → Oom.Miss true q1166 → Oom.Miss true q1212 → Oom.Miss true q762 → False) (q1213 : Oom.Miss false (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1211 (Oom.dot (Int.ofNat 1) q1163 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1211 (Oom.dot
                                 (Int.ofNat 1) q1030 Oom.dotZ))) → False) (q1214 : Oom.Miss true q1007) (q1215 : Oom.Miss true q1123) (q1216 : Oom.Miss true q593) (q1217 : Oom.Miss true q1166) (q1218 : Oom.Miss true q762)
                                 (q1219 : Oom.Miss true (Oom.dot (Int.negSucc 90) Oom.dotU (Oom.dot (Int.ofNat 1) q1163 q215))) (q1220 : Oom.Miss true q1034) => have q1222 := (fun (q1221 : Oom.Miss true q1212) =>
                                 q1210 q1214 q1215 q1216 q1217 q1221 q1218 :); have q1229 := (fun (q1223 : Oom.Holds true q1212) => have q1227 := (Oom.fuse_pos _ _ _ _ _ _ q1226 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) false _ q1219 q1223 :); (q1213 q1227 (@Oom.fuse_pos _ _ _ _ q1212 q1034 (@Oom.fuse_both _ _ _ _ _ q1033 (@Oom.fuse_cancel _ _ _ _ q215 q1033 q1067 q1211 _ _ (@Eq.refl ℤ
                                 (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 90))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1220 q1223) :) :); (Oom.pivot _ _ q1222 q1229 :)
                               let q1232 := Oom.L q21
                               let q1233 := Oom.dot (Int.negSucc 92) Oom.dotU (Oom.dot (Int.ofNat 1) q1232 q215)
                               have q1244 := Oom.fuse_left _ _ _ _ _ _ q469 q1211 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1245 := Oom.fuse_cancel _ _ _ _ _ _ q1244 q1232 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1246 := Oom.fuse_both _ _ _ _ _ _ q1245 Oom.dotU (Int.ofNat 1) (Int.negSucc 92) (Int.negSucc 91) (@Eq.refl ℤ (Int.negSucc 91))
                               have q1250 := fun (q1231 : Oom.Miss true q1007 → Oom.Miss true q1123 → Oom.Miss true q593 → Oom.Miss true q1166 → Oom.Miss true q1233 → False) (q1234 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1232 (Oom.dot (Int.ofNat 1) q1211 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1232 (Oom.dot (Int.ofNat 1) q759 Oom.dotZ))) → False)
                                 (q1235 : Oom.Miss true q1007) (q1236 : Oom.Miss true q1123) (q1237 : Oom.Miss true q593) (q1238 : Oom.Miss true q1166) (q1239 : Oom.Miss true q1212) (q1240 : Oom.Miss true q762) => have q1242 := (fun
                                 (q1241 : Oom.Miss true q1233) => q1231 q1235 q1236 q1237 q1238 q1241 :); have q1249 := (fun (q1243 : Oom.Holds true q1233) => have q1247 := (Oom.fuse_pos _ _ _ _ _ _ q1246 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1239 q1243 :); (q1234 q1247 (@Oom.fuse_pos _ _ _ _ q1233 q762 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q215 _ q801 q1232 _ _ (@Eq.refl ℤ
                                 (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 91))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1240 q1243) :) :); (Oom.pivot _ _ q1242 q1249 :)
                               let q1252 := q17 + q21
                               let q1253 := Oom.L q1252
                               let q1254 := Oom.dot (Int.negSucc 93) Oom.dotU (Oom.dot (Int.ofNat 1) q1253 q215)
                               have q1264 := Oom.fuse_left _ _ _ _ _ _ q469 q1232 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1265 := Oom.fuse_cancel _ _ _ _ _ _ q1264 q1253 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1266 := Oom.fuse_both _ _ _ _ _ _ q1265 Oom.dotU (Int.ofNat 1) (Int.negSucc 93) (Int.negSucc 92) (@Eq.refl ℤ (Int.negSucc 92))
                               have q1270 := fun (q1251 : Oom.Miss true q1007 → Oom.Miss true q1123 → Oom.Miss true q1254 → Oom.Miss true q593 → False) (q1255 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1253 q144)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1253 (Oom.dot (Int.ofNat 1) q1232 Oom.dotZ))) → False) (q1256 : Oom.Miss true q1007)
                                 (q1257 : Oom.Miss true q1123) (q1258 : Oom.Miss true q593) (q1259 : Oom.Miss true q1166) (q1260 : Oom.Miss true q1233) => have q1262 := (fun (q1261 : Oom.Miss true q1254) => q1251 q1256 q1257 q1261 q1258 :);
                                 have q1269 := (fun (q1263 : Oom.Holds true q1254) => have q1267 := (Oom.fuse_pos _ _ _ _ _ _ q1266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1260 q1263 :); (q1255
                                 (@Oom.fuse_pos _ _ _ _ q1254 q1166 (@Oom.fuse_both _ _ _ _ _ q209 (@Oom.fuse_cancel _ _ _ q144 q215 q209 q478 q1253 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 92))) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1259 q1263) q1267 :) :); (Oom.pivot _ _ q1262 q1269 :)
                               let q1272 := Oom.L (q205 * q1252)
                               let q1273 := Oom.dot (Int.negSucc 93) Oom.dotU (Oom.dot (Int.ofNat 1) q1272 q147)
                               have q1282 := Oom.fuse_left _ _ _ _ _ _ q853 q1253 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1283 := Oom.fuse_cancel _ _ _ _ _ _ q1282 q1272 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1284 := Oom.fuse_both _ _ _ _ _ _ q1283 Oom.dotU (Int.ofNat 0) (Int.negSucc 93) (Int.negSucc 93) (@Eq.refl ℤ (Int.negSucc 93))
                               have q1288 := fun (q1271 : Oom.Miss true q1007 → Oom.Miss true q1123 → Oom.Miss true q1273 → False) (q1274 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1272 (Oom.dot
                                 (Int.ofNat 1) q1253 q839))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1272 Oom.dotZ)) → False) (q1275 : Oom.Miss true q1007) (q1276 : Oom.Miss true q1123)
                                 (q1277 : Oom.Miss true q1254) (q1278 : Oom.Miss true q593) => have q1280 := (fun (q1279 : Oom.Miss true q1273) => q1271 q1275 q1276 q1279 :); have q1287 := (fun (q1281 : Oom.Holds true q1273) =>
                                 have q1285 := (Oom.fuse_pos _ _ _ _ _ _ q1284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1277 q1281 :); (q1274 q1285 (@Oom.fuse_pos _ _ _ _ q1273 q593
                                 (@Oom.fuse_both _ _ _ _ _ q147 (@Oom.fuse_cancel _ _ _ _ q147 q147 q468 q1272 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) _ _ q1278 q1281) :) :); (Oom.pivot _ _ q1280 q1287 :)
                               let q1290 := Oom.L q22
                               let q1291 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1290 (Oom.dot (Int.ofNat 1) q1272 Oom.dotZ))
                               have q1299 := Oom.fuse_right _ _ _ _ _ _ q683 q1272 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1300 := Oom.fuse_cancel _ _ _ _ _ _ q1299 q1290 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1301 := Oom.fuse_both _ _ _ _ _ _ q1300 Oom.dotU (Int.negSucc 93) (Int.ofNat 0) (Int.negSucc 93) (@Eq.refl ℤ (Int.negSucc 93))
                               have q1304 := fun (q1289 : Oom.Miss false q1291 → False) (q1292 : Oom.Miss true q1007 → Oom.Miss true q1123 → Oom.Miss true (Oom.dot (Int.negSucc 93) Oom.dotU (Oom.dot (Int.ofNat 1) q1290 q147)) → False)
                                 (q1293 : Oom.Miss true q1007) (q1294 : Oom.Miss true q1123) (q1295 : Oom.Miss true q1273) => have q1297 := (fun (q1296 : Oom.Miss false q1291) => q1289 q1296 :); have q1303 := (fun
                                 (q1298 : Oom.Holds false q1291) => have q1302 := (Oom.fuse_pos _ _ _ _ _ _ q1301 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1295 q1298 :); (q1292 q1293 q1294 q1302 :) :);
                                 (Oom.pivot _ _ q1297 q1303 :)
                               let q1306 := Oom.L q23
                               let q1307 := Oom.dot (Int.negSucc 94) Oom.dotU (Oom.dot (Int.ofNat 1) q1306 q147)
                               have q1315 := Oom.fuse_left _ _ _ _ _ _ q468 q1119 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1316 := Oom.fuse_cancel _ _ _ _ _ _ q1315 q1306 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1317 := Oom.fuse_both _ _ _ _ _ _ q1316 Oom.dotU (Int.ofNat 1) (Int.negSucc 94) (Int.negSucc 93) (@Eq.refl ℤ (Int.negSucc 93))
                               have q1319 := Oom.fuse_left _ _ _ _ _ _ q468 q1290 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1320 := Oom.fuse_cancel _ _ _ _ _ _ q1319 q1306 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1321 := Oom.fuse_both _ _ _ _ _ _ q1320 Oom.dotU (Int.ofNat 1) (Int.negSucc 94) (Int.negSucc 93) (@Eq.refl ℤ (Int.negSucc 93))
                               have q1324 := fun (q1305 : Oom.Miss true q1007 → Oom.Miss true q1307 → False) (q1308 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1306 (Oom.dot
                                 (Int.ofNat 1) q1119 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1306 (Oom.dot (Int.ofNat 1) q1290 Oom.dotZ))) → False) (q1309 : Oom.Miss true q1007)
                                 (q1310 : Oom.Miss true q1123) (q1311 : Oom.Miss true (Oom.dot (Int.negSucc 93) Oom.dotU (Oom.dot (Int.ofNat 1) q1290 q147))) => have q1313 := (fun (q1312 : Oom.Miss true q1307) => q1305 q1309 q1312 :);
                                 have q1323 := (fun (q1314 : Oom.Holds true q1307) => have q1318 := (Oom.fuse_pos _ _ _ _ _ _ q1317 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1310 q1314 :);
                                 have q1322 := (Oom.fuse_pos _ _ _ _ _ _ q1321 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1311 q1314 :); (q1308 q1318 q1322 :) :); (Oom.pivot _ _ q1313 q1323 :)
                               let q1326 := Oom.L q24
                               let q1327 := Oom.dot (Int.negSucc 95) Oom.dotU (Oom.dot (Int.ofNat 1) q1326 q147)
                               have q1333 := Oom.fuse_left _ _ _ _ _ _ q468 q1006 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1334 := Oom.fuse_cancel _ _ _ _ _ _ q1333 q1326 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1335 := Oom.fuse_both _ _ _ _ _ _ q1334 Oom.dotU (Int.ofNat 1) (Int.negSucc 95) (Int.negSucc 94) (@Eq.refl ℤ (Int.negSucc 94))
                               have q1337 := Oom.fuse_left _ _ _ _ _ _ q468 q1306 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1338 := Oom.fuse_cancel _ _ _ _ _ _ q1337 q1326 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1339 := Oom.fuse_both _ _ _ _ _ _ q1338 Oom.dotU (Int.ofNat 1) (Int.negSucc 95) (Int.negSucc 94) (@Eq.refl ℤ (Int.negSucc 94))
                               have q1343 := fun (q1325 : Oom.Miss true q1327 → False) (q1328 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1326 (Oom.dot (Int.ofNat 1) q1006 Oom.dotZ))) → Oom.Miss false (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1326 (Oom.dot (Int.ofNat 1) q1306 Oom.dotZ))) → False) (q1329 : Oom.Miss true q1007) (q1330 : Oom.Miss true q1307) => have q1341 := (fun
                                 (q1332 : Oom.Holds true q1327) => have q1336 := (Oom.fuse_pos _ _ _ _ _ _ q1335 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1329 q1332 :);
                                 have q1340 := (Oom.fuse_pos _ _ _ _ _ _ q1339 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1330 q1332 :); (q1328 q1336 q1340 :) :);
                                 (Oom.pivot _ _ (fun (q1331 : Oom.Miss true q1327) => q1325 q1331) q1341 :)
                               let q1345 := Oom.L q4
                               let q1346 := Oom.dot (Int.negSucc 0) q1345 Oom.dotZ
                               let q1347 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1326 q1346)
                               have q1350 := Oom.fuse_right _ _ _ _ _ _ q366 q143 (Int.negSucc 2) (Int.ofNat 3) rfl
                               have q1351 := Oom.fuse_left _ _ _ _ _ _ q1350 q1345 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1352 := Oom.fuse_cancel _ _ _ _ _ _ q1351 q1326 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1353 := Oom.fuse_both _ _ _ _ _ _ q1352 Oom.dotU (Int.ofNat 0) (Int.negSucc 95) (Int.ofNat 96) (@Eq.refl ℤ (Int.ofNat 96))
                               let q1355 := Oom.L q3
                               let q1356 := Oom.dot (Int.negSucc 0) q1355 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ)
                               let q1357 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1345 q1356)
                               let q1360 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1355 Oom.dotZ)
                               have q1362 := fun (q1354 : Oom.Miss false q1357) (q1358 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ))) (q1359 : Oom.Miss false q1360) =>
                                 Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1345 _ q1356 _ (@Oom.Order.step _ _ _ q1355 _ _ rfl) rfl) q1354) q1358 q1359
                               have q1363 := Oom.fuse_left _ _ _ _ _ _ q1350 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1364 := Oom.fuse_left _ _ _ _ _ _ q1363 q1355 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1365 := Oom.fuse_cancel _ _ _ _ _ _ q1364 q1345 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1366 := Oom.fuse_both _ _ _ _ _ _ q1365 Oom.dotU (Int.ofNat 0) (Int.negSucc 95) (Int.ofNat 96) (@Eq.refl ℤ (Int.ofNat 96))
                               have q1367 := Oom.fuse_cancel _ _ _ _ _ _ q406 q143 (Int.ofNat 3) (Int.negSucc 2) rfl
                               have q1368 := Oom.fuse_left _ _ _ _ _ _ q1367 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1369 := Oom.fuse_cancel _ _ _ _ _ _ q1368 q1355 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1370 := Oom.fuse_both _ _ _ _ _ _ q1369 Oom.dotU (Int.ofNat 96) (Int.negSucc 63) (Int.ofNat 32) (@Eq.refl ℤ (Int.ofNat 32))
                               have q1371 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 32))
                               have q1372 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 31) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 32)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 32)))
                               have q1373 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.V (shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1374 := Oom.fuse_both _ _ _ _ _ _ q1373 Oom.dotU (Int.ofNat 32) (Int.negSucc 31) (Int.ofNat 0) rfl
                               have q1375 := Oom.fuse_pos _ _ _ _ _ _ q1374 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1372
                               have q1376 := Oom.fuse_left _ _ _ _ _ _ q196 (Oom.V (shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1377 := Oom.fuse_cancel _ _ _ _ _ _ q1376 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1378 := Oom.fuse_both _ _ _ _ _ _ q1377 Oom.dotU (Int.ofNat 0) (Int.negSucc 31) (Int.ofNat 32) (@Eq.refl ℤ (Int.ofNat 32))
                               have q1379 := Oom.fuse_neg _ _ _ _ _ _ q1378 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1375
                               have q1380 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 32)) Oom.dotZ)))) _ q1371 q1379
                               have q1381 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1382 := Oom.fuse_both _ _ _ _ _ _ q1381 Oom.dotU (Int.ofNat 32) (Int.negSucc 31) (Int.ofNat 0) rfl
                               have q1383 := Oom.fuse_pos _ _ _ _ _ _ q1382 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1380)
                               let q1385 := q17 + q2
                               let q1386 := Oom.L (q205 * q1385)
                               let q1387 := Oom.dot (Int.negSucc 0) q1386 Oom.dotZ
                               let q1388 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1355 q1387)
                               have q1390 := fun (q1384 : Oom.Miss false q1388) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ q3 rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1386 q1355 _ q1387 rfl) q1384)
                               let q1392 := Oom.L q1385
                               let q1393 := Oom.dot (Int.negSucc 0) q1392 q256
                               let q1394 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1386 q1393)
                               let q1397 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1392 Oom.dotZ)
                               have q1399 := fun (q1391 : Oom.Miss false q1394) (q1395 : Oom.Miss false q257) (q1396 : Oom.Miss false q1397) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1386 _ q1393 _
                                 (@Oom.Order.step _ _ q206 q1392 _ q256 rfl) rfl) q1391) q1395 q1396
                               have q1400 := Oom.fuse_left _ _ _ _ _ _ q1350 q206 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1401 := Oom.fuse_left _ _ _ _ _ _ q1400 q1392 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1402 := Oom.fuse_cancel _ _ _ _ _ _ q1401 q1386 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1403 := Oom.fuse_both _ _ _ _ _ _ q1402 Oom.dotU (Int.ofNat 0) (Int.negSucc 63) (Int.ofNat 64) (@Eq.refl ℤ (Int.ofNat 64))
                               have q1404 := Oom.fuse_both _ _ _ _ _ _ q372 q143 (Int.ofNat 3) (Int.negSucc 0) (Int.ofNat 2) rfl
                               have q1405 := Oom.fuse_left _ _ _ _ _ _ q1404 q206 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1406 := Oom.fuse_cancel _ _ _ _ _ _ q1405 q1392 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1407 := Oom.fuse_both _ _ _ _ _ _ q1406 Oom.dotU (Int.ofNat 64) (Int.ofNat 0) (Int.ofNat 64) (@Eq.refl ℤ (Int.ofNat 64))
                               have q1408 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q365 q411 q416 q424)
                               have q1409 := Oom.fuse_cancel _ _ _ _ _ _ q406 q143 (Int.ofNat 2) (Int.negSucc 1) rfl
                               have q1410 := Oom.fuse_cancel _ _ _ _ _ _ q1409 q206 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1411 := Oom.fuse_both _ _ _ _ _ _ q1410 Oom.dotU (Int.ofNat 64) (Int.negSucc 63) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1412 := Oom.fuse_pos _ _ _ _ _ _ q1411 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1408
                               have q1413 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q1385))
                               have q1414 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1392 q156)) q1413
                               have q1415 := Oom.fuse_pos _ _ _ _ _ _ q1407 rfl rfl rfl true _ q1412 q1414
                               have q1416 := Oom.fuse_neg _ _ _ _ _ _ q1403 rfl rfl rfl false false q1415
                               have q1417 := Oom.fuse_right _ _ _ _ _ _ q49 q143 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1418 := Oom.fuse_cancel _ _ _ _ _ _ q1417 q1392 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1419 := Oom.fuse_both _ _ _ _ _ _ q1418 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q1420 := Oom.fuse_both _ _ _ _ _ _ q1204 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q1421 := Oom.fuse_pos _ _ _ _ _ _ q1420 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q201)
                               have q1422 := Oom.fuse_pos _ _ _ _ _ _ q1419 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1421 q1414
                               let q1423 := Oom.dot (Int.negSucc 63) Oom.dotU (Oom.dot (Int.ofNat 1) q1386 q147)
                               have q1424 := Oom.FM.Forward.constImp (Oom.Miss false q1423) _ q1422
                               have q1425 := Oom.fuse_pos _ _ _ _ _ _ q175 rfl rfl rfl false _ q414 (Oom.FM.Forward.toHolds _ _ q201)
                               have q1426 := Oom.fuse_pos _ _ _ _ _ _ q355 rfl rfl rfl false _ q1425 q1408
                               have q1427 := Oom.FM.Forward.constImp (Oom.Miss false q1423) _ q1426
                               have q1428 := Oom.FM.Forward.lift3 _ _ _ _ q1399 q1416 q1427 q1424
                               have q1429 := Oom.fuse_cancel _ _ _ _ _ _ q1367 q1386 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1430 := Oom.fuse_both _ _ _ _ _ _ q1429 Oom.dotU (Int.ofNat 64) (Int.negSucc 63) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1431 := Oom.fuse_pos _ _ _ _ _ _ q1430 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1428)
                               have q1432 := Oom.fuse_left _ _ _ _ _ _ q1350 q1386 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1433 := Oom.fuse_cancel _ _ _ _ _ _ q1432 q1355 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1434 := Oom.fuse_both _ _ _ _ _ _ q1433 Oom.dotU (Int.ofNat 0) (Int.negSucc 63) (Int.ofNat 64) (@Eq.refl ℤ (Int.ofNat 64))
                               have q1435 := Oom.fuse_neg _ _ _ _ _ _ q1434 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1431
                               have q1436 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1390 q1435)
                               have q1437 := Oom.fuse_pos _ _ _ _ _ _ q1370 rfl rfl rfl true _ q1383 q1436
                               have q1438 := Oom.fuse_neg _ _ _ _ _ _ q1366 rfl rfl rfl false false q1437
                               have q1439 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 33)
                               have q1440 := Oom.fuse_cancel _ _ _ _ _ _ q1439 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1441 := Oom.fuse_both _ _ _ _ _ _ q1440 Oom.dotU (Int.negSucc 0) (Int.negSucc 31) (Int.negSucc 0) rfl
                               have q1442 := Oom.fuse_pos _ _ _ _ _ _ q1441 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1380)
                               let q1443 := Oom.dot (Int.negSucc 95) Oom.dotU (Oom.dot (Int.ofNat 1) q1345 q147)
                               have q1444 := Oom.FM.Forward.constImp (Oom.Miss false q1443) _ q1442
                               have q1445 := Oom.fuse_cancel _ _ _ _ _ _ q468 q1355 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1446 := Oom.fuse_both _ _ _ _ _ _ q1445 Oom.dotU (Int.negSucc 0) (Int.negSucc 63) (Int.negSucc 64) rfl
                               have q1447 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.negSucc 64) (Int.ofNat 0) (Int.negSucc 64) rfl
                               have q1448 := Oom.fuse_pos _ _ _ _ _ _ q1447 rfl rfl rfl false _ q414 (Oom.FM.Forward.toHolds _ _ q201)
                               have q1449 := Oom.fuse_pos _ _ _ _ _ _ q1446 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1448 q1436
                               have q1450 := Oom.FM.Forward.constImp (Oom.Miss false q1443) _ q1449
                               have q1451 := Oom.FM.Forward.lift3 _ _ _ _ q1362 q1438 q1444 q1450
                               have q1452 := Oom.fuse_cancel _ _ _ _ _ _ q1367 q1345 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1453 := Oom.fuse_both _ _ _ _ _ _ q1452 Oom.dotU (Int.ofNat 96) (Int.negSucc 95) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1454 := Oom.fuse_pos _ _ _ _ _ _ q1453 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1451)
                               have q1455 := Oom.fuse_neg _ _ _ _ _ _ q1353 rfl rfl rfl true true q1454
                               have q1456 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q24))
                               have q1458 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q23))
                               have q1463 := fun (q1460 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1272 (Oom.dot (Int.ofNat 1) q1253 q839)))) (q1461 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1272 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q205 q1252 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1272 _ _ _ (@Oom.Order.step _ _ q206 q1253 _ q839 rfl) rfl) q1460) q1461
                               have q1464 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1252))
                               have q1466 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q21))
                               have q1467 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q20))
                               have q1473 := fun (q1470 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1099 (Oom.dot (Int.ofNat 1) q1076 q839)))) (q1471 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1099 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q205 q1075 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1099 _ _ _ (@Oom.Order.step _ _ q206 q1076 _ q839 rfl) rfl) q1470) q1471
                               have q1474 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1075))
                               have q1476 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q13))
                               have q1478 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q12))
                               have q1483 := fun (q1480 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q962 (Oom.dot (Int.ofNat 1) q929 (Oom.dot (Int.ofNat 1) (Oom.L 65536) Oom.dotZ))))) (q1481 : Oom.Miss false
                                 (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q962 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q10 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q962 _ _ _
                                 (@Oom.Order.step _ _ _ q929 _ _ rfl) rfl) q1480) q1481
                               have q1484 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q10))
                               have q1490 := fun (q1487 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q836 (Oom.dot (Int.ofNat 1) q809 q839)))) (q1488 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q836 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q205 q808 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q836 _ _ _ (@Oom.Order.step _ _ q206 q809 _ q839 rfl) rfl) q1487) q1488
                               have q1491 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q808))
                               have q1493 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q7))
                               have q1495 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (width β + 1))
                               have q1496 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q6))
                               have q1514 := Oom.fuse_left _ _ _ _ _ _ q49 q206 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1515 := Oom.fuse_left _ _ _ _ _ _ q1514 q594 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1516 := Oom.fuse_cancel _ _ _ _ _ _ q1515 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1517 := Oom.fuse_both _ _ _ _ _ _ q1516 Oom.dotU (Int.ofNat 1) (Int.negSucc 31) (Int.negSucc 30) rfl
                               have q1520 := Oom.fuse_left _ _ _ _ _ _ q49 q143 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1521 := Oom.fuse_left _ _ _ _ _ _ q1520 q594 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1522 := Oom.fuse_cancel _ _ _ _ _ _ q1521 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1523 := Oom.fuse_both _ _ _ _ _ _ q1522 Oom.dotU (Int.ofNat 12) (Int.negSucc 31) (Int.negSucc 19) rfl
                               have q1525 := Oom.fuse_left _ _ _ _ _ _ q164 q594 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1526 := Oom.fuse_cancel _ _ _ _ _ _ q1525 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1527 := Oom.fuse_both _ _ _ _ _ _ q1526 Oom.dotU (Int.ofNat 5) (Int.negSucc 31) (Int.negSucc 26) rfl
                               have q1529 := Oom.fuse_left _ _ _ _ _ _ q346 q206 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1530 := Oom.fuse_left _ _ _ _ _ _ q1529 q594 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1531 := Oom.fuse_cancel _ _ _ _ _ _ q1530 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1532 := Oom.fuse_both _ _ _ _ _ _ q1531 Oom.dotU (Int.ofNat 1) (Int.negSucc 31) (Int.negSucc 30) rfl
                               have q1534 := Oom.fuse_left _ _ _ _ _ _ q496 q206 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1535 := Oom.fuse_left _ _ _ _ _ _ q1534 q594 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1536 := Oom.fuse_cancel _ _ _ _ _ _ q1535 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1537 := Oom.fuse_both _ _ _ _ _ _ q1536 Oom.dotU (Int.ofNat 19) (Int.negSucc 31) (Int.negSucc 12) rfl
                               have q1539 := Oom.fuse_left _ _ _ _ _ _ q1529 q426 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1540 := Oom.fuse_left _ _ _ _ _ _ q1539 q594 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1541 := Oom.fuse_cancel _ _ _ _ _ _ q1540 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1542 := Oom.fuse_both _ _ _ _ _ _ q1541 Oom.dotU (Int.ofNat 19) (Int.negSucc 31) (Int.negSucc 12) rfl
                               have q1544 := Oom.fuse_left _ _ _ _ _ _ q49 q426 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1545 := Oom.fuse_left _ _ _ _ _ _ q1544 q594 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1546 := Oom.fuse_cancel _ _ _ _ _ _ q1545 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1547 := Oom.fuse_both _ _ _ _ _ _ q1546 Oom.dotU (Int.ofNat 5) (Int.negSucc 31) (Int.negSucc 26) rfl
                               have q1549 := Oom.fuse_left _ _ _ _ _ _ q50 q594 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1550 := Oom.fuse_cancel _ _ _ _ _ _ q1549 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1551 := Oom.fuse_both _ _ _ _ _ _ q1550 Oom.dotU (Int.ofNat 5) (Int.negSucc 31) (Int.negSucc 26) rfl
                               have q1553 := Oom.fuse_left _ _ _ _ _ _ q49 (Oom.L k) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1554 := Oom.fuse_left _ _ _ _ _ _ q1553 q594 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1555 := Oom.fuse_cancel _ _ _ _ _ _ q1554 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1556 := Oom.fuse_both _ _ _ _ _ _ q1555 Oom.dotU (Int.ofNat 5) (Int.negSucc 31) (Int.negSucc 26) rfl
                               have q1560 := fun (q1498 : Oom.Miss false (Oom.dot (Int.negSucc 31) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) Oom.dotZ)) → False)
                                 (q1499 : Oom.Miss false q257 → Oom.Miss false q597 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ)) → Oom.Miss false q599 → Oom.Miss true (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q598)) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q600)) → Oom.Miss true
                                 (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q601)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q602)) → Oom.Miss true
                                 (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q603)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                 (2 ^ shield 32)) q604)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q605)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                 (2 ^ shield 32)) q606)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q608)) → False) (q1500 : Oom.Miss false q257) (q1501 : Oom.Miss false q597)
                                 (q1502 : Oom.Miss false q599) (q1503 : Oom.Miss true (Oom.dot (Int.negSucc 19) Oom.dotU q600)) (q1504 : Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU q601)) (q1505 : Oom.Miss true (Oom.dot
                                 (Int.negSucc 30) Oom.dotU q602)) (q1506 : Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q603)) (q1507 : Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q604)) (q1508 : Oom.Miss true (Oom.dot
                                 (Int.negSucc 26) Oom.dotU q605)) (q1509 : Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU q606)) (q1510 : Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU q608)) => have q1512 := (fun
                                 (q1511 : Oom.Miss false (Oom.dot (Int.negSucc 31) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) Oom.dotZ))) => q1498 q1511 :); have q1518 := (Oom.weaken true false (Int.negSucc 30)
                                 (Int.negSucc 0) q598 rfl q1502 :); have q1559 := (fun (q1513 : Oom.Holds false (Oom.dot (Int.negSucc 31) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) Oom.dotZ))) =>
                                 have q1519 := (Oom.fuse_pos _ _ _ _ _ _ q1517 rfl rfl rfl true _ q1518 q1513 :); have q1524 := (Oom.fuse_pos _ _ _ _ _ _ q1523 rfl rfl rfl true _ q1503 q1513 :); have q1528 := (Oom.fuse_pos _ _ _ _ _ _ q1527
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1504 q1513 :); have q1533 := (Oom.fuse_pos _ _ _ _ _ _ q1532 rfl rfl rfl true _ q1505 q1513 :);
                                 have q1538 := (Oom.fuse_pos _ _ _ _ _ _ q1537 rfl rfl rfl true _ q1506 q1513 :); have q1543 := (Oom.fuse_pos _ _ _ _ _ _ q1542 rfl rfl rfl true _ q1507 q1513 :);
                                 have q1548 := (Oom.fuse_pos _ _ _ _ _ _ q1547 rfl rfl rfl true _ q1508 q1513 :); have q1552 := (Oom.fuse_pos _ _ _ _ _ _ q1551 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) true _ q1509 q1513 :); have q1557 := (Oom.fuse_pos _ _ _ _ _ _ q1556 rfl rfl rfl true _ q1510 q1513 :); (q1499 q1500 q1501 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                                 (@Oom.fuse_cancel _ _ _ _ _ _ q30 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 26))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true
                                 (Int.negSucc 0) rfl) q1513) q1502 q1519 q1524 q1528 q1533 q1538 q1543 q1548 q1552 q1557 :) :); (Oom.pivot _ _ q1512 q1559 :)
                               let q1562 := Oom.L (k + width α)
                               let q1563 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1562 (Oom.dot (Int.negSucc 0) q594 Oom.dotZ))
                               let q1565 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q256
                               let q1566 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q144
                               let q1567 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q91
                               let q1568 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q334
                               let q1569 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q442
                               let q1570 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q531
                               let q1571 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q534
                               let q1572 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q607
                               let q1573 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) (Oom.dot (Int.ofNat 1) q594 Oom.dotZ)
                               have q1590 := Oom.fuse_right _ _ _ _ _ _ q49 q594 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1591 := Oom.fuse_cancel _ _ _ _ _ _ q1590 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1592 := Oom.fuse_both _ _ _ _ _ _ q1591 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q1594 := Oom.fuse_right _ _ _ _ _ _ q1514 q594 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1595 := Oom.fuse_cancel _ _ _ _ _ _ q1594 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1596 := Oom.fuse_both _ _ _ _ _ _ q1595 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q1598 := Oom.fuse_left _ _ _ _ _ _ q1594 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1599 := Oom.fuse_cancel _ _ _ _ _ _ q1598 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1600 := Oom.fuse_both _ _ _ _ _ _ q1599 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q1602 := Oom.fuse_right _ _ _ _ _ _ q1520 q594 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1603 := Oom.fuse_left _ _ _ _ _ _ q1602 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1604 := Oom.fuse_cancel _ _ _ _ _ _ q1603 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1605 := Oom.fuse_both _ _ _ _ _ _ q1604 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
                               have q1607 := Oom.fuse_right _ _ _ _ _ _ q164 q594 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1608 := Oom.fuse_left _ _ _ _ _ _ q1607 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1609 := Oom.fuse_cancel _ _ _ _ _ _ q1608 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1610 := Oom.fuse_both _ _ _ _ _ _ q1609 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q1612 := Oom.fuse_right _ _ _ _ _ _ q1529 q594 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1613 := Oom.fuse_left _ _ _ _ _ _ q1612 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1614 := Oom.fuse_cancel _ _ _ _ _ _ q1613 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1615 := Oom.fuse_both _ _ _ _ _ _ q1614 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q1617 := Oom.fuse_right _ _ _ _ _ _ q1534 q594 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1618 := Oom.fuse_left _ _ _ _ _ _ q1617 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1619 := Oom.fuse_cancel _ _ _ _ _ _ q1618 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1620 := Oom.fuse_both _ _ _ _ _ _ q1619 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
                               have q1622 := Oom.fuse_right _ _ _ _ _ _ q1539 q594 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1623 := Oom.fuse_left _ _ _ _ _ _ q1622 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1624 := Oom.fuse_cancel _ _ _ _ _ _ q1623 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1625 := Oom.fuse_both _ _ _ _ _ _ q1624 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
                               have q1627 := Oom.fuse_right _ _ _ _ _ _ q1544 q594 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1628 := Oom.fuse_left _ _ _ _ _ _ q1627 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1629 := Oom.fuse_cancel _ _ _ _ _ _ q1628 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1630 := Oom.fuse_both _ _ _ _ _ _ q1629 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q1632 := Oom.fuse_right _ _ _ _ _ _ q50 q594 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1633 := Oom.fuse_left _ _ _ _ _ _ q1632 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1634 := Oom.fuse_cancel _ _ _ _ _ _ q1633 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1635 := Oom.fuse_both _ _ _ _ _ _ q1634 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q1637 := Oom.fuse_right _ _ _ _ _ _ q1553 q594 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1638 := Oom.fuse_left _ _ _ _ _ _ q1637 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1639 := Oom.fuse_cancel _ _ _ _ _ _ q1638 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1640 := Oom.fuse_both _ _ _ _ _ _ q1639 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q1642 := Oom.fuse_cancel _ _ _ _ _ _ q49 q594 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1643 := Oom.fuse_left _ _ _ _ _ _ q1642 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1644 := Oom.fuse_cancel _ _ _ _ _ _ q1643 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1645 := Oom.fuse_both _ _ _ _ _ _ q1644 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q1650 := fun (q1561 : Oom.Miss false q1563 → False) (q1564 : Oom.Miss false q257 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 Oom.dotZ)) → Oom.Miss false (Oom.dot
                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 q256)) → Oom.Miss true (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 q1565)) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 q1566)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1562 q1567)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 q1568)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1562 q1569)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 q1570)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1562 q1571)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) (Oom.dot (Int.ofNat 1)
                                 (Oom.L 1) Oom.dotZ)))) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 q1572)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 q1573)) → False)
                                 (q1574 : Oom.Miss false q257) (q1575 : Oom.Miss false q597) (q1576 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ))) (q1577 : Oom.Miss false q599)
                                 (q1578 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q598))) (q1579 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                 (2 ^ shield 32)) q600))) (q1580 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q601))) (q1581 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q602))) (q1582 : Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q603))) (q1583 : Oom.Miss true (Oom.dot
                                 (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q604))) (q1584 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q605)))
                                 (q1585 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q606))) (q1586 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                 (2 ^ shield 32)) q608))) => have q1588 := (fun (q1587 : Oom.Miss false q1563) => q1561 q1587 :); have q1647 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 5) (Oom.dot (Int.negSucc 0) (Oom.L
                                 (2 ^ shield 32)) Oom.dotZ) rfl q1576 :); have q1649 := (fun (q1589 : Oom.Holds false q1563) => have q1593 := (Oom.fuse_pos _ _ _ _ _ _ q1592 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) false _ q1575 q1589 :); have q1597 := (Oom.fuse_pos _ _ _ _ _ _ q1596 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1577 q1589 :);
                                 have q1601 := (Oom.fuse_pos _ _ _ _ _ _ q1600 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1578 q1589 :);
                                 have q1606 := (Oom.fuse_pos _ _ _ _ _ _ q1605 rfl rfl rfl true _ q1579 q1589 :); have q1611 := (Oom.fuse_pos _ _ _ _ _ _ q1610 rfl rfl rfl true _ q1580 q1589 :);
                                 have q1616 := (Oom.fuse_pos _ _ _ _ _ _ q1615 rfl rfl rfl true _ q1581 q1589 :); have q1621 := (Oom.fuse_pos _ _ _ _ _ _ q1620 rfl rfl rfl true _ q1582 q1589 :);
                                 have q1626 := (Oom.fuse_pos _ _ _ _ _ _ q1625 rfl rfl rfl true _ q1583 q1589 :); have q1631 := (Oom.fuse_pos _ _ _ _ _ _ q1630 rfl rfl rfl true _ q1584 q1589 :);
                                 have q1636 := (Oom.fuse_pos _ _ _ _ _ _ q1635 rfl rfl rfl true _ q1585 q1589 :); have q1641 := (Oom.fuse_pos _ _ _ _ _ _ q1640 rfl rfl rfl true _ q1586 q1589 :);
                                 have q1646 := (Oom.fuse_pos _ _ _ _ _ _ q1645 rfl rfl rfl true _ q1576 q1589 :); (q1564 q1574 q1593 q1647 q1597 q1601 q1606 q1611 q1616 q1621 q1626 q1631 q1636 q1641 q1646 :) :);
                                 (Oom.pivot _ _ q1588 q1649 :)
                               have q1651 := Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (k + width α))
                               let q1653 := Oom.L q2
                               let q1654 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1653 (Oom.dot (Int.negSucc 0) q1562 Oom.dotZ))
                               let q1656 := Oom.dot (Int.negSucc 0) q1653 Oom.dotZ
                               have q1674 := Oom.fuse_right _ _ _ _ _ _ q49 q1562 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1675 := Oom.fuse_cancel _ _ _ _ _ _ q1674 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1676 := Oom.fuse_both _ _ _ _ _ _ q1675 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1678 := Oom.fuse_right _ _ _ _ _ _ q1514 q1562 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1679 := Oom.fuse_cancel _ _ _ _ _ _ q1678 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1680 := Oom.fuse_both _ _ _ _ _ _ q1679 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1682 := Oom.fuse_left _ _ _ _ _ _ q1514 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1683 := Oom.fuse_right _ _ _ _ _ _ q1682 q1562 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1684 := Oom.fuse_cancel _ _ _ _ _ _ q1683 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1685 := Oom.fuse_both _ _ _ _ _ _ q1684 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q1687 := Oom.fuse_left _ _ _ _ _ _ q1520 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1688 := Oom.fuse_right _ _ _ _ _ _ q1687 q1562 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1689 := Oom.fuse_cancel _ _ _ _ _ _ q1688 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1690 := Oom.fuse_both _ _ _ _ _ _ q1689 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
                               have q1692 := Oom.fuse_left _ _ _ _ _ _ q164 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1693 := Oom.fuse_right _ _ _ _ _ _ q1692 q1562 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1694 := Oom.fuse_cancel _ _ _ _ _ _ q1693 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1695 := Oom.fuse_both _ _ _ _ _ _ q1694 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q1697 := Oom.fuse_left _ _ _ _ _ _ q1529 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1698 := Oom.fuse_right _ _ _ _ _ _ q1697 q1562 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1699 := Oom.fuse_cancel _ _ _ _ _ _ q1698 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1700 := Oom.fuse_both _ _ _ _ _ _ q1699 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q1702 := Oom.fuse_left _ _ _ _ _ _ q1534 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1703 := Oom.fuse_right _ _ _ _ _ _ q1702 q1562 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1704 := Oom.fuse_cancel _ _ _ _ _ _ q1703 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1705 := Oom.fuse_both _ _ _ _ _ _ q1704 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
                               have q1707 := Oom.fuse_left _ _ _ _ _ _ q1539 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1708 := Oom.fuse_right _ _ _ _ _ _ q1707 q1562 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1709 := Oom.fuse_cancel _ _ _ _ _ _ q1708 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1710 := Oom.fuse_both _ _ _ _ _ _ q1709 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
                               have q1712 := Oom.fuse_left _ _ _ _ _ _ q1544 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1713 := Oom.fuse_right _ _ _ _ _ _ q1712 q1562 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1714 := Oom.fuse_cancel _ _ _ _ _ _ q1713 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1715 := Oom.fuse_both _ _ _ _ _ _ q1714 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q1717 := Oom.fuse_left _ _ _ _ _ _ q50 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1718 := Oom.fuse_right _ _ _ _ _ _ q1717 q1562 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1719 := Oom.fuse_cancel _ _ _ _ _ _ q1718 q1653 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1720 := Oom.fuse_both _ _ _ _ _ _ q1719 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q1722 := Oom.fuse_left _ _ _ _ _ _ q1553 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1723 := Oom.fuse_right _ _ _ _ _ _ q1722 q1562 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1724 := Oom.fuse_cancel _ _ _ _ _ _ q1723 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1725 := Oom.fuse_both _ _ _ _ _ _ q1724 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q1727 := Oom.fuse_left _ _ _ _ _ _ q49 q594 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1728 := Oom.fuse_left _ _ _ _ _ _ q1727 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1729 := Oom.fuse_right _ _ _ _ _ _ q1728 q1562 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1730 := Oom.fuse_cancel _ _ _ _ _ _ q1729 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1731 := Oom.fuse_both _ _ _ _ _ _ q1730 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                               have q1735 := fun (q1652 : Oom.Miss false q1654 → False) (q1655 : Oom.Miss false q257 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1656) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q256)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1653 q1565)) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q1566)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1653 q1567)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q1568)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1653 q1569)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q1570)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1653 q1571)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) (Oom.dot (Int.ofNat 1)
                                 (Oom.L 1) Oom.dotZ)))) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q1572)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q1573)) → False)
                                 (q1657 : Oom.Miss false q257) (q1658 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 Oom.dotZ))) (q1659 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ))) (q1660 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 q256))) (q1661 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU
                                 (Oom.dot (Int.negSucc 0) q1562 q1565))) (q1662 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 q1566))) (q1663 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1562 q1567))) (q1664 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 q1568))) (q1665 : Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1562 q1569))) (q1666 : Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 q1570))) (q1667 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1562 q1571))) (q1668 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) (Oom.dot (Int.ofNat 1)
                                 (Oom.L 1) Oom.dotZ))))) (q1669 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 q1572))) (q1670 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1562 q1573))) => have q1672 := (fun (q1671 : Oom.Miss false q1654) => q1652 q1671 :); have q1734 := (fun (q1673 : Oom.Holds false q1654) => have q1677 := (Oom.fuse_pos _ _ _ _ _ _ q1676
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1658 q1673 :); have q1681 := (Oom.fuse_pos _ _ _ _ _ _ q1680 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) false _ q1660 q1673 :); have q1686 := (Oom.fuse_pos _ _ _ _ _ _ q1685 rfl rfl rfl true _ q1661 q1673 :); have q1691 := (Oom.fuse_pos _ _ _ _ _ _ q1690 rfl rfl rfl true _ q1662 q1673 :);
                                 have q1696 := (Oom.fuse_pos _ _ _ _ _ _ q1695 rfl rfl rfl true _ q1663 q1673 :); have q1701 := (Oom.fuse_pos _ _ _ _ _ _ q1700 rfl rfl rfl true _ q1664 q1673 :);
                                 have q1706 := (Oom.fuse_pos _ _ _ _ _ _ q1705 rfl rfl rfl true _ q1665 q1673 :); have q1711 := (Oom.fuse_pos _ _ _ _ _ _ q1710 rfl rfl rfl true _ q1666 q1673 :);
                                 have q1716 := (Oom.fuse_pos _ _ _ _ _ _ q1715 rfl rfl rfl true _ q1667 q1673 :); have q1721 := (Oom.fuse_pos _ _ _ _ _ _ q1720 rfl rfl rfl true _ q1668 q1673 :);
                                 have q1726 := (Oom.fuse_pos _ _ _ _ _ _ q1725 rfl rfl rfl true _ q1669 q1673 :); have q1732 := (Oom.fuse_pos _ _ _ _ _ _ q1731 rfl rfl rfl true _ q1670 q1673 :);
                                 (q1655 q1657 q1677 q1659 q1681 q1686 q1691 q1696 q1701 q1706 q1711 q1716 q1721 q1726 q1732 :) :); (Oom.pivot _ _ q1672 q1734 :)
                               have q1736 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                               let q1738 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1392 q1656)
                               have q1757 := Oom.fuse_right _ _ _ _ _ _ q49 q1653 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1758 := Oom.fuse_cancel _ _ _ _ _ _ q1757 q1392 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1759 := Oom.fuse_both _ _ _ _ _ _ q1758 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q1761 := Oom.fuse_right _ _ _ _ _ _ q1514 q1653 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1762 := Oom.fuse_cancel _ _ _ _ _ _ q1761 q1392 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1763 := Oom.fuse_both _ _ _ _ _ _ q1762 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q1765 := Oom.fuse_right _ _ _ _ _ _ q1682 q1653 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1766 := Oom.fuse_cancel _ _ _ _ _ _ q1765 q1392 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1767 := Oom.fuse_both _ _ _ _ _ _ q1766 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q1769 := Oom.fuse_right _ _ _ _ _ _ q1687 q1653 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1770 := Oom.fuse_cancel _ _ _ _ _ _ q1769 q1392 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1771 := Oom.fuse_both _ _ _ _ _ _ q1770 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
                               have q1773 := Oom.fuse_right _ _ _ _ _ _ q1692 q1653 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1774 := Oom.fuse_cancel _ _ _ _ _ _ q1773 q1392 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1775 := Oom.fuse_both _ _ _ _ _ _ q1774 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q1777 := Oom.fuse_right _ _ _ _ _ _ q1697 q1653 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1778 := Oom.fuse_cancel _ _ _ _ _ _ q1777 q1392 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1779 := Oom.fuse_both _ _ _ _ _ _ q1778 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q1781 := Oom.fuse_right _ _ _ _ _ _ q1702 q1653 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1782 := Oom.fuse_cancel _ _ _ _ _ _ q1781 q1392 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1783 := Oom.fuse_both _ _ _ _ _ _ q1782 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
                               have q1785 := Oom.fuse_right _ _ _ _ _ _ q1707 q1653 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1786 := Oom.fuse_cancel _ _ _ _ _ _ q1785 q1392 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1787 := Oom.fuse_both _ _ _ _ _ _ q1786 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
                               have q1789 := Oom.fuse_right _ _ _ _ _ _ q1712 q1653 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1790 := Oom.fuse_cancel _ _ _ _ _ _ q1789 q1392 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1791 := Oom.fuse_both _ _ _ _ _ _ q1790 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q1793 := Oom.fuse_right _ _ _ _ _ _ q1717 q1653 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1794 := Oom.fuse_cancel _ _ _ _ _ _ q1793 q1392 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1795 := Oom.fuse_both _ _ _ _ _ _ q1794 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q1797 := Oom.fuse_right _ _ _ _ _ _ q1722 q1653 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1798 := Oom.fuse_cancel _ _ _ _ _ _ q1797 q1392 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1799 := Oom.fuse_both _ _ _ _ _ _ q1798 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q1801 := Oom.fuse_right _ _ _ _ _ _ q1728 q1653 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1802 := Oom.fuse_cancel _ _ _ _ _ _ q1801 q1392 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1803 := Oom.fuse_both _ _ _ _ _ _ q1802 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q1807 := fun (q1737 : Oom.Miss false q1738 → False) (q1739 : Oom.Miss false q257 → Oom.Miss false q1397 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                 (2 ^ shield 32)) Oom.dotZ)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1393) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1392 q1565)) → Oom.Miss true (Oom.dot
                                 (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q1392 q1566)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1392 q1567)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1392 q1568)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q1392 q1569)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1392 q1570)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1392 q1571)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1392 (Oom.dot
                                 (Int.negSucc 0) (Oom.L (2 ^ shield 32)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1392 q1572)) → Oom.Miss true (Oom.dot
                                 (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1392 q1573)) → False) (q1740 : Oom.Miss false q257) (q1741 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1656)) (q1742 : Oom.Miss false (Oom.dot
                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ))) (q1743 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q256))) (q1744 : Oom.Miss true
                                 (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q1565))) (q1745 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q1566))) (q1746 : Oom.Miss true (Oom.dot
                                 (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q1567))) (q1747 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q1568))) (q1748 : Oom.Miss true (Oom.dot
                                 (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q1569))) (q1749 : Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q1570))) (q1750 : Oom.Miss true (Oom.dot
                                 (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q1571))) (q1751 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) (Oom.dot
                                 (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))) (q1752 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q1572))) (q1753 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1653 q1573))) => have q1755 := (fun (q1754 : Oom.Miss false q1738) => q1737 q1754 :); have q1806 := (fun (q1756 : Oom.Holds false q1738) => have q1760 := (Oom.fuse_pos _ _ _ _ _ _ q1759
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1741 q1756 :); have q1764 := (Oom.fuse_pos _ _ _ _ _ _ q1763 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) false _ q1743 q1756 :); have q1768 := (Oom.fuse_pos _ _ _ _ _ _ q1767 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1744 q1756 :);
                                 have q1772 := (Oom.fuse_pos _ _ _ _ _ _ q1771 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1745 q1756 :); have q1776 := (Oom.fuse_pos _ _ _ _ _ _ q1775 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1746 q1756 :); have q1780 := (Oom.fuse_pos _ _ _ _ _ _ q1779 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1747 q1756 :);
                                 have q1784 := (Oom.fuse_pos _ _ _ _ _ _ q1783 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1748 q1756 :); have q1788 := (Oom.fuse_pos _ _ _ _ _ _ q1787 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1749 q1756 :); have q1792 := (Oom.fuse_pos _ _ _ _ _ _ q1791 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1750 q1756 :);
                                 have q1796 := (Oom.fuse_pos _ _ _ _ _ _ q1795 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1751 q1756 :); have q1800 := (Oom.fuse_pos _ _ _ _ _ _ q1799 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1752 q1756 :); have q1804 := (Oom.fuse_pos _ _ _ _ _ _ q1803 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1753 q1756 :);
                                 (q1739 q1740 q1760 q1742 q1764 q1768 q1772 q1776 q1780 q1784 q1788 q1792 q1796 q1800 q1804 :) :); (Oom.pivot _ _ q1755 q1806 :)
                               have q1808 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q1385))
                               let q1811 := Oom.dot (Int.ofNat 1) q206 q144
                               let q1812 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q1811
                               let q1813 := Oom.dot (Int.ofNat 1) q206 q91
                               let q1814 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q1813
                               let q1815 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q39
                               let q1816 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q41
                               let q1817 := Oom.dot (Int.ofNat 1) q426 q39
                               let q1818 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q1817
                               let q1819 := Oom.dot (Int.ofNat 1) q426 q839
                               let q1820 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q1819
                               let q1821 := Oom.dot (Int.ofNat 1) q206 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                               let q1822 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q1821
                               let q1823 := Oom.dot (Int.ofNat 1) (Oom.L k) q839
                               let q1824 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q1823
                               let q1825 := Oom.dot (Int.ofNat 1) q594 q839
                               let q1826 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q1825
                               have q1844 := Oom.fuse_right _ _ _ _ _ _ q49 q206 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1845 := Oom.fuse_right _ _ _ _ _ _ q1844 q1392 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1846 := Oom.fuse_cancel _ _ _ _ _ _ q1845 q1386 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1847 := Oom.fuse_both _ _ _ _ _ _ q1846 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q1849 := Oom.fuse_left _ _ _ _ _ _ q1844 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1850 := Oom.fuse_right _ _ _ _ _ _ q1849 q1392 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1851 := Oom.fuse_cancel _ _ _ _ _ _ q1850 q1386 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1852 := Oom.fuse_both _ _ _ _ _ _ q1851 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q1854 := Oom.fuse_cancel _ _ _ _ _ _ q1520 q206 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1855 := Oom.fuse_left _ _ _ _ _ _ q1854 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1856 := Oom.fuse_right _ _ _ _ _ _ q1855 q1392 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1857 := Oom.fuse_cancel _ _ _ _ _ _ q1856 q1386 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1858 := Oom.fuse_both _ _ _ _ _ _ q1857 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) rfl
                               have q1860 := Oom.fuse_cancel _ _ _ _ _ _ q164 q206 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1861 := Oom.fuse_left _ _ _ _ _ _ q1860 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1862 := Oom.fuse_right _ _ _ _ _ _ q1861 q1392 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1863 := Oom.fuse_cancel _ _ _ _ _ _ q1862 q1386 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1864 := Oom.fuse_both _ _ _ _ _ _ q1863 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                               have q1866 := Oom.fuse_right _ _ _ _ _ _ q346 q206 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1867 := Oom.fuse_left _ _ _ _ _ _ q1866 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1868 := Oom.fuse_right _ _ _ _ _ _ q1867 q1392 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1869 := Oom.fuse_cancel _ _ _ _ _ _ q1868 q1386 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1870 := Oom.fuse_both _ _ _ _ _ _ q1869 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                               have q1872 := Oom.fuse_right _ _ _ _ _ _ q496 q206 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1873 := Oom.fuse_left _ _ _ _ _ _ q1872 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1874 := Oom.fuse_right _ _ _ _ _ _ q1873 q1392 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1875 := Oom.fuse_cancel _ _ _ _ _ _ q1874 q1386 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1876 := Oom.fuse_both _ _ _ _ _ _ q1875 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) rfl
                               have q1878 := Oom.fuse_left _ _ _ _ _ _ q1866 q426 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1879 := Oom.fuse_left _ _ _ _ _ _ q1878 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1880 := Oom.fuse_right _ _ _ _ _ _ q1879 q1392 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1881 := Oom.fuse_cancel _ _ _ _ _ _ q1880 q1386 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1882 := Oom.fuse_both _ _ _ _ _ _ q1881 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) rfl
                               have q1884 := Oom.fuse_cancel _ _ _ _ _ _ q49 q206 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1885 := Oom.fuse_left _ _ _ _ _ _ q1884 q426 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1886 := Oom.fuse_left _ _ _ _ _ _ q1885 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1887 := Oom.fuse_right _ _ _ _ _ _ q1886 q1392 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1888 := Oom.fuse_cancel _ _ _ _ _ _ q1887 q1386 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1889 := Oom.fuse_both _ _ _ _ _ _ q1888 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                               have q1891 := Oom.fuse_cancel _ _ _ _ _ _ q50 q206 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q1892 := Oom.fuse_left _ _ _ _ _ _ q1891 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1893 := Oom.fuse_right _ _ _ _ _ _ q1892 q1392 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1894 := Oom.fuse_cancel _ _ _ _ _ _ q1893 q1386 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1895 := Oom.fuse_both _ _ _ _ _ _ q1894 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                               have q1897 := Oom.fuse_left _ _ _ _ _ _ q1884 (Oom.L k) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1898 := Oom.fuse_left _ _ _ _ _ _ q1897 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1899 := Oom.fuse_right _ _ _ _ _ _ q1898 q1392 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1900 := Oom.fuse_cancel _ _ _ _ _ _ q1899 q1386 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1901 := Oom.fuse_both _ _ _ _ _ _ q1900 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                               have q1903 := Oom.fuse_left _ _ _ _ _ _ q1884 q594 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1904 := Oom.fuse_left _ _ _ _ _ _ q1903 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1905 := Oom.fuse_right _ _ _ _ _ _ q1904 q1392 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1906 := Oom.fuse_cancel _ _ _ _ _ _ q1905 q1386 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1907 := Oom.fuse_both _ _ _ _ _ _ q1906 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                               have q1911 := fun (q1809 : Oom.Miss false q1394 → Oom.Miss false q257 → Oom.Miss false q1397 → False) (q1810 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                 (2 ^ shield 32)) Oom.dotZ)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1387) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1386 (Oom.dot (Int.negSucc 0) (Oom.L
                                 (2 ^ shield 32)) Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q1386 q1812)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1386 q1814)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1386 q1815)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1386 q1816)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q1386 q1818)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1386 q1820)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1386 q1822)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1386 q1824)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1386 q1826)) → False) (q1827 : Oom.Miss false q257) (q1828 : Oom.Miss false q1397)
                                 (q1829 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ))) (q1830 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1393)) (q1831 : Oom.Miss true
                                 (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1392 q1565))) (q1832 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q1392 q1566))) (q1833 : Oom.Miss true (Oom.dot
                                 (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1392 q1567))) (q1834 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1392 q1568))) (q1835 : Oom.Miss true (Oom.dot
                                 (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q1392 q1569))) (q1836 : Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q1392 q1570))) (q1837 : Oom.Miss true (Oom.dot
                                 (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1392 q1571))) (q1838 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1392 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) (Oom.dot
                                 (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))) (q1839 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1392 q1572))) (q1840 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1392 q1573))) => have q1842 := (fun (q1841 : Oom.Miss false q1394) => q1809 q1841 q1827 q1828 :); have q1910 := (fun (q1843 : Oom.Holds false q1394) =>
                                 have q1848 := (Oom.fuse_pos _ _ _ _ _ _ q1847 rfl rfl rfl false _ q1830 q1843 :); have q1853 := (Oom.fuse_pos _ _ _ _ _ _ q1852 rfl rfl rfl true _ q1831 q1843 :);
                                 have q1859 := (Oom.fuse_pos _ _ _ _ _ _ q1858 rfl rfl rfl true _ q1832 q1843 :); have q1865 := (Oom.fuse_pos _ _ _ _ _ _ q1864 rfl rfl rfl true _ q1833 q1843 :);
                                 have q1871 := (Oom.fuse_pos _ _ _ _ _ _ q1870 rfl rfl rfl true _ q1834 q1843 :); have q1877 := (Oom.fuse_pos _ _ _ _ _ _ q1876 rfl rfl rfl true _ q1835 q1843 :);
                                 have q1883 := (Oom.fuse_pos _ _ _ _ _ _ q1882 rfl rfl rfl true _ q1836 q1843 :); have q1890 := (Oom.fuse_pos _ _ _ _ _ _ q1889 rfl rfl rfl true _ q1837 q1843 :);
                                 have q1896 := (Oom.fuse_pos _ _ _ _ _ _ q1895 rfl rfl rfl true _ q1838 q1843 :); have q1902 := (Oom.fuse_pos _ _ _ _ _ _ q1901 rfl rfl rfl true _ q1839 q1843 :);
                                 have q1908 := (Oom.fuse_pos _ _ _ _ _ _ q1907 rfl rfl rfl true _ q1840 q1843 :); (q1810 q1829 q1848 q1853 q1859 q1865 q1871 q1877 q1883 q1890 q1896 q1902 q1908 :) :); (Oom.pivot _ _ q1842 q1910 :)
                               have q1929 := Oom.fuse_right _ _ _ _ _ _ q49 q1386 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1930 := Oom.fuse_cancel _ _ _ _ _ _ q1929 q1355 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1931 := Oom.fuse_both _ _ _ _ _ _ q1930 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q1933 := Oom.fuse_left _ _ _ _ _ _ q49 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1934 := Oom.fuse_right _ _ _ _ _ _ q1933 q1386 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1935 := Oom.fuse_cancel _ _ _ _ _ _ q1934 q1355 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q1936 := Oom.fuse_both _ _ _ _ _ _ q1935 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q1938 := Oom.fuse_left _ _ _ _ _ _ q1520 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1939 := Oom.fuse_left _ _ _ _ _ _ q1938 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1940 := Oom.fuse_right _ _ _ _ _ _ q1939 q1386 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1941 := Oom.fuse_cancel _ _ _ _ _ _ q1940 q1355 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1942 := Oom.fuse_both _ _ _ _ _ _ q1941 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) rfl
                               have q1944 := Oom.fuse_left _ _ _ _ _ _ q164 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1945 := Oom.fuse_left _ _ _ _ _ _ q1944 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1946 := Oom.fuse_right _ _ _ _ _ _ q1945 q1386 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1947 := Oom.fuse_cancel _ _ _ _ _ _ q1946 q1355 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1948 := Oom.fuse_both _ _ _ _ _ _ q1947 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                               have q1950 := Oom.fuse_left _ _ _ _ _ _ q346 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1951 := Oom.fuse_right _ _ _ _ _ _ q1950 q1386 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1952 := Oom.fuse_cancel _ _ _ _ _ _ q1951 q1355 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1953 := Oom.fuse_both _ _ _ _ _ _ q1952 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q1955 := Oom.fuse_left _ _ _ _ _ _ q496 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1956 := Oom.fuse_right _ _ _ _ _ _ q1955 q1386 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1957 := Oom.fuse_cancel _ _ _ _ _ _ q1956 q1355 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1958 := Oom.fuse_both _ _ _ _ _ _ q1957 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
                               have q1960 := Oom.fuse_left _ _ _ _ _ _ q346 q426 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1961 := Oom.fuse_left _ _ _ _ _ _ q1960 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1962 := Oom.fuse_right _ _ _ _ _ _ q1961 q1386 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1963 := Oom.fuse_cancel _ _ _ _ _ _ q1962 q1355 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1964 := Oom.fuse_both _ _ _ _ _ _ q1963 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) rfl
                               have q1966 := Oom.fuse_left _ _ _ _ _ _ q49 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1967 := Oom.fuse_left _ _ _ _ _ _ q1966 q426 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1968 := Oom.fuse_left _ _ _ _ _ _ q1967 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1969 := Oom.fuse_right _ _ _ _ _ _ q1968 q1386 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1970 := Oom.fuse_cancel _ _ _ _ _ _ q1969 q1355 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1971 := Oom.fuse_both _ _ _ _ _ _ q1970 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                               have q1973 := Oom.fuse_left _ _ _ _ _ _ q50 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1974 := Oom.fuse_left _ _ _ _ _ _ q1973 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1975 := Oom.fuse_right _ _ _ _ _ _ q1974 q1386 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1976 := Oom.fuse_cancel _ _ _ _ _ _ q1975 q1355 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1977 := Oom.fuse_both _ _ _ _ _ _ q1976 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                               have q1979 := Oom.fuse_left _ _ _ _ _ _ q1966 (Oom.L k) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1980 := Oom.fuse_left _ _ _ _ _ _ q1979 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1981 := Oom.fuse_right _ _ _ _ _ _ q1980 q1386 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1982 := Oom.fuse_cancel _ _ _ _ _ _ q1981 q1355 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1983 := Oom.fuse_both _ _ _ _ _ _ q1982 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                               have q1985 := Oom.fuse_left _ _ _ _ _ _ q1966 q594 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q1986 := Oom.fuse_left _ _ _ _ _ _ q1985 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1987 := Oom.fuse_right _ _ _ _ _ _ q1986 q1386 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q1988 := Oom.fuse_cancel _ _ _ _ _ _ q1987 q1355 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q1989 := Oom.fuse_both _ _ _ _ _ _ q1988 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                               have q1993 := fun (q1912 : Oom.Miss false q1388 → False) (q1913 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                 (2 ^ shield 32)) Oom.dotZ)) → Oom.Miss false q1360 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q1356) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1355 q1812)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1355 q1814)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1355 q1815)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q1355 q1816)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1355 q1818)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1355 q1820)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1355 q1822)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1355 q1824)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1355 q1826)) → False) (q1914 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ))) (q1915 : Oom.Miss false (Oom.dot
                                 (Int.negSucc 0) Oom.dotU q1387)) (q1916 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1386 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ)))) (q1917 : Oom.Miss true
                                 (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q1386 q1812))) (q1918 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1386 q1814))) (q1919 : Oom.Miss true (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1386 q1815))) (q1920 : Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q1386 q1816))) (q1921 : Oom.Miss true (Oom.dot
                                 (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q1386 q1818))) (q1922 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1386 q1820))) (q1923 : Oom.Miss true (Oom.dot
                                 (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1386 q1822))) (q1924 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1386 q1824))) (q1925 : Oom.Miss true (Oom.dot
                                 (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1386 q1826))) => have q1927 := (fun (q1926 : Oom.Miss false q1388) => q1912 q1926 :); have q1992 := (fun (q1928 : Oom.Holds false q1388) =>
                                 have q1932 := (Oom.fuse_pos _ _ _ _ _ _ q1931 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1915 q1928 :);
                                 have q1937 := (Oom.fuse_pos _ _ _ _ _ _ q1936 rfl rfl rfl true _ q1916 q1928 :); have q1943 := (Oom.fuse_pos _ _ _ _ _ _ q1942 rfl rfl rfl true _ q1917 q1928 :);
                                 have q1949 := (Oom.fuse_pos _ _ _ _ _ _ q1948 rfl rfl rfl true _ q1918 q1928 :); have q1954 := (Oom.fuse_pos _ _ _ _ _ _ q1953 rfl rfl rfl true _ q1919 q1928 :);
                                 have q1959 := (Oom.fuse_pos _ _ _ _ _ _ q1958 rfl rfl rfl true _ q1920 q1928 :); have q1965 := (Oom.fuse_pos _ _ _ _ _ _ q1964 rfl rfl rfl true _ q1921 q1928 :);
                                 have q1972 := (Oom.fuse_pos _ _ _ _ _ _ q1971 rfl rfl rfl true _ q1922 q1928 :); have q1978 := (Oom.fuse_pos _ _ _ _ _ _ q1977 rfl rfl rfl true _ q1923 q1928 :);
                                 have q1984 := (Oom.fuse_pos _ _ _ _ _ _ q1983 rfl rfl rfl true _ q1924 q1928 :); have q1990 := (Oom.fuse_pos _ _ _ _ _ _ q1989 rfl rfl rfl true _ q1925 q1928 :);
                                 (q1913 q1914 q1932 q1937 q1943 q1949 q1954 q1959 q1965 q1972 q1978 q1984 q1990 :) :); (Oom.pivot _ _ q1927 q1992 :)
                               let q1996 := Oom.dot (Int.ofNat 1) Oom.dotU q1346
                               let q1997 := Oom.dot (Int.negSucc 0) q1345 q1811
                               let q1998 := Oom.dot (Int.ofNat 12) Oom.dotU q1997
                               let q1999 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1345 q1813)
                               let q2000 := Oom.dot (Int.negSucc 0) q1345 q39
                               let q2001 := Oom.dot (Int.ofNat 1) Oom.dotU q2000
                               let q2002 := Oom.dot (Int.negSucc 0) q1345 q41
                               let q2003 := Oom.dot (Int.ofNat 19) Oom.dotU q2002
                               let q2004 := Oom.dot (Int.negSucc 0) q1345 q1817
                               let q2005 := Oom.dot (Int.ofNat 19) Oom.dotU q2004
                               let q2006 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1345 q1819)
                               let q2007 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1345 q1821)
                               let q2008 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1345 q1825)
                               have q2024 := Oom.fuse_right _ _ _ _ _ _ q49 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2025 := Oom.fuse_right _ _ _ _ _ _ q2024 q1355 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2026 := Oom.fuse_cancel _ _ _ _ _ _ q2025 q1345 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q2027 := Oom.fuse_both _ _ _ _ _ _ q2026 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                               have q2029 := Oom.fuse_right _ _ _ _ _ _ q1938 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2030 := Oom.fuse_right _ _ _ _ _ _ q2029 q1355 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2031 := Oom.fuse_cancel _ _ _ _ _ _ q2030 q1345 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q2032 := Oom.fuse_both _ _ _ _ _ _ q2031 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
                               have q2034 := Oom.fuse_right _ _ _ _ _ _ q1944 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2035 := Oom.fuse_right _ _ _ _ _ _ q2034 q1355 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2036 := Oom.fuse_cancel _ _ _ _ _ _ q2035 q1345 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q2037 := Oom.fuse_both _ _ _ _ _ _ q2036 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q2039 := Oom.fuse_right _ _ _ _ _ _ q346 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2040 := Oom.fuse_right _ _ _ _ _ _ q2039 q1355 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2041 := Oom.fuse_cancel _ _ _ _ _ _ q2040 q1345 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q2042 := Oom.fuse_both _ _ _ _ _ _ q2041 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q2044 := Oom.fuse_right _ _ _ _ _ _ q496 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2045 := Oom.fuse_right _ _ _ _ _ _ q2044 q1355 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2046 := Oom.fuse_cancel _ _ _ _ _ _ q2045 q1345 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q2047 := Oom.fuse_both _ _ _ _ _ _ q2046 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
                               have q2049 := Oom.fuse_right _ _ _ _ _ _ q1960 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2050 := Oom.fuse_right _ _ _ _ _ _ q2049 q1355 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2051 := Oom.fuse_cancel _ _ _ _ _ _ q2050 q1345 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q2052 := Oom.fuse_both _ _ _ _ _ _ q2051 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
                               have q2054 := Oom.fuse_right _ _ _ _ _ _ q1967 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2055 := Oom.fuse_right _ _ _ _ _ _ q2054 q1355 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2056 := Oom.fuse_cancel _ _ _ _ _ _ q2055 q1345 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q2057 := Oom.fuse_both _ _ _ _ _ _ q2056 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q2059 := Oom.fuse_right _ _ _ _ _ _ q1973 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2060 := Oom.fuse_right _ _ _ _ _ _ q2059 q1355 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2061 := Oom.fuse_cancel _ _ _ _ _ _ q2060 q1345 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q2062 := Oom.fuse_both _ _ _ _ _ _ q2061 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q2064 := Oom.fuse_right _ _ _ _ _ _ q1979 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2065 := Oom.fuse_right _ _ _ _ _ _ q2064 q1355 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2066 := Oom.fuse_cancel _ _ _ _ _ _ q2065 q1345 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q2067 := Oom.fuse_both _ _ _ _ _ _ q2066 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q2069 := Oom.fuse_right _ _ _ _ _ _ q1985 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2070 := Oom.fuse_right _ _ _ _ _ _ q2069 q1355 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2071 := Oom.fuse_cancel _ _ _ _ _ _ q2070 q1345 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q2072 := Oom.fuse_both _ _ _ _ _ _ q2071 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q2076 := fun (q1994 : Oom.Miss false q1357 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ)) → Oom.Miss false q1360 → False)
                                 (q1995 : Oom.Miss true q1996 → Oom.Miss true q1998 → Oom.Miss true q1999 → Oom.Miss true q2001 → Oom.Miss true q2003 → Oom.Miss true q2005 → Oom.Miss true q2006 → Oom.Miss true q2007 → Oom.Miss true (Oom.dot
                                 (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1345 q1823)) → Oom.Miss true q2008 → False) (q2009 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                 (2 ^ shield 32)) Oom.dotZ))) (q2010 : Oom.Miss false q1360) (q2011 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q1356)) (q2012 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1355 q1812))) (q2013 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1355 q1814))) (q2014 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1355 q1815))) (q2015 : Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q1355 q1816))) (q2016 : Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1355 q1818))) (q2017 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1355 q1820))) (q2018 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1355 q1822))) (q2019 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1355 q1824))) (q2020 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1355 q1826))) => have q2022 := (fun (q2021 : Oom.Miss false q1357) => q1994 q2021 q2009 q2010 :); have q2075 := (fun (q2023 : Oom.Holds false q1357) =>
                                 have q2028 := (Oom.fuse_pos _ _ _ _ _ _ q2027 rfl rfl rfl true _ q2011 q2023 :); have q2033 := (Oom.fuse_pos _ _ _ _ _ _ q2032 rfl rfl rfl true _ q2012 q2023 :);
                                 have q2038 := (Oom.fuse_pos _ _ _ _ _ _ q2037 rfl rfl rfl true _ q2013 q2023 :); have q2043 := (Oom.fuse_pos _ _ _ _ _ _ q2042 rfl rfl rfl true _ q2014 q2023 :);
                                 have q2048 := (Oom.fuse_pos _ _ _ _ _ _ q2047 rfl rfl rfl true _ q2015 q2023 :); have q2053 := (Oom.fuse_pos _ _ _ _ _ _ q2052 rfl rfl rfl true _ q2016 q2023 :);
                                 have q2058 := (Oom.fuse_pos _ _ _ _ _ _ q2057 rfl rfl rfl true _ q2017 q2023 :); have q2063 := (Oom.fuse_pos _ _ _ _ _ _ q2062 rfl rfl rfl true _ q2018 q2023 :);
                                 have q2068 := (Oom.fuse_pos _ _ _ _ _ _ q2067 rfl rfl rfl true _ q2019 q2023 :); have q2073 := (Oom.fuse_pos _ _ _ _ _ _ q2072 rfl rfl rfl true _ q2020 q2023 :);
                                 (q1995 q2028 q2033 q2038 q2043 q2048 q2053 q2058 q2063 q2068 q2073 :) :); (Oom.pivot _ _ q2022 q2075 :)
                               let q2079 := Oom.dot (Int.negSucc 0) q1345 q839
                               have q2092 := Oom.fuse_right _ _ _ _ _ _ q1966 (Oom.L k) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2093 := Oom.fuse_left _ _ _ _ _ _ q2092 q1345 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2094 := Oom.fuse_cancel _ _ _ _ _ _ q2093 q668 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q2095 := Oom.fuse_both _ _ _ _ _ _ q2094 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q2100 := fun (q2077 : Oom.Miss false q669 → False)
                                 (q2078 : Oom.Miss true q1996 → Oom.Miss true q1998 → Oom.Miss true q1999 → Oom.Miss true q2001 → Oom.Miss true q2003 → Oom.Miss true q2005 → Oom.Miss true q2006 → Oom.Miss true q2007 → Oom.Miss true (Oom.dot
                                 (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q668 q2079)) → Oom.Miss true q2008 → False) (q2080 : Oom.Miss true q1996) (q2081 : Oom.Miss true q1998) (q2082 : Oom.Miss true q1999)
                                 (q2083 : Oom.Miss true q2001) (q2084 : Oom.Miss true q2003) (q2085 : Oom.Miss true q2005) (q2086 : Oom.Miss true q2006) (q2087 : Oom.Miss true q2007) (q2088 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU
                                 (Oom.dot (Int.negSucc 0) q1345 q1823))) (q2089 : Oom.Miss true q2008) => have q2098 := (fun (q2091 : Oom.Holds false q669) => have q2096 := (Oom.fuse_pos _ _ _ _ _ _ q2095 rfl rfl rfl true _ q2088 q2091 :);
                                 (q2078 q2080 q2081 q2082 q2083 q2084 q2085 q2086 q2087 q2096 q2089 :) :); (Oom.pivot _ _ (fun (q2090 : Oom.Miss false q669) => q2077 q2090) q2098 :)
                               let q2102 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q712 q2079)
                               have q2118 := Oom.fuse_right _ _ _ _ _ _ q49 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2119 := Oom.fuse_right _ _ _ _ _ _ q2118 q1345 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2120 := Oom.fuse_left _ _ _ _ _ _ q2119 q668 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2121 := Oom.fuse_cancel _ _ _ _ _ _ q2120 q712 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2122 := Oom.fuse_both _ _ _ _ _ _ q2121 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) rfl
                               have q2124 := Oom.fuse_left _ _ _ _ _ _ q2118 q594 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2125 := Oom.fuse_right _ _ _ _ _ _ q2124 q1345 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2126 := Oom.fuse_cancel _ _ _ _ _ _ q2125 q712 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2127 := Oom.fuse_both _ _ _ _ _ _ q2126 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q2130 := fun (q2101 : Oom.Miss true q1996 → Oom.Miss true q1998 → Oom.Miss true q1999 → Oom.Miss true q2102 → Oom.Miss true q2001 → Oom.Miss true q2003 → Oom.Miss true q2005 → Oom.Miss true q2006 → Oom.Miss true q2007 → False)
                                 (q2103 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q712 (Oom.dot (Int.ofNat 1) q668 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q712
                                 (Oom.dot (Int.ofNat 1) q594 Oom.dotZ))) → False) (q2104 : Oom.Miss true q1996) (q2105 : Oom.Miss true q1998) (q2106 : Oom.Miss true q1999) (q2107 : Oom.Miss true q2001) (q2108 : Oom.Miss true q2003)
                                 (q2109 : Oom.Miss true q2005) (q2110 : Oom.Miss true q2006) (q2111 : Oom.Miss true q2007) (q2112 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q668 q2079)))
                                 (q2113 : Oom.Miss true q2008) => have q2116 := (fun (q2114 : Oom.Miss true q2102) => q2101 q2104 q2105 q2106 q2114 q2107 q2108 q2109 q2110 q2111 :); have q2129 := (fun (q2117 : Oom.Holds true q2102) =>
                                 have q2123 := (Oom.fuse_pos _ _ _ _ _ _ q2122 rfl rfl rfl false _ q2112 q2117 :); have q2128 := (Oom.fuse_pos _ _ _ _ _ _ q2127 rfl rfl rfl false _ q2113 q2117 :); (q2103 q2123 q2128 :) :);
                                 (Oom.pivot _ _ q2116 q2129 :)
                               let q2132 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q740 q2079)
                               have q2147 := Oom.fuse_left _ _ _ _ _ _ q2118 q426 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2148 := Oom.fuse_right _ _ _ _ _ _ q2147 q1345 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2149 := Oom.fuse_cancel _ _ _ _ _ _ q2148 q740 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2150 := Oom.fuse_both _ _ _ _ _ _ q2149 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q2152 := Oom.fuse_right _ _ _ _ _ _ q50 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2153 := Oom.fuse_right _ _ _ _ _ _ q2152 q1345 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2154 := Oom.fuse_cancel _ _ _ _ _ _ q2153 q740 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2155 := Oom.fuse_both _ _ _ _ _ _ q2154 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q2158 := fun (q2131 : Oom.Miss true q1996 → Oom.Miss true q1998 → Oom.Miss true q2132 → Oom.Miss true q1999 → Oom.Miss true q2102 → Oom.Miss true q2001 → Oom.Miss true q2003 → Oom.Miss true q2005 → False)
                                 (q2133 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q740 q534)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q740 (Oom.dot (Int.ofNat 1)
                                 (Oom.L 1) Oom.dotZ))) → False) (q2134 : Oom.Miss true q1996) (q2135 : Oom.Miss true q1998) (q2136 : Oom.Miss true q1999) (q2137 : Oom.Miss true q2102) (q2138 : Oom.Miss true q2001)
                                 (q2139 : Oom.Miss true q2003) (q2140 : Oom.Miss true q2005) (q2141 : Oom.Miss true q2006) (q2142 : Oom.Miss true q2007) => have q2145 := (fun (q2143 : Oom.Miss true q2132) =>
                                 q2131 q2134 q2135 q2143 q2136 q2137 q2138 q2139 q2140 :); have q2157 := (fun (q2146 : Oom.Holds true q2132) => have q2151 := (Oom.fuse_pos _ _ _ _ _ _ q2150 rfl rfl rfl false _ q2141 q2146 :);
                                 have q2156 := (Oom.fuse_pos _ _ _ _ _ _ q2155 rfl rfl rfl false _ q2142 q2146 :); (q2133 q2151 q2156 :) :); (Oom.pivot _ _ q2145 q2157 :)
                               let q2161 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q759 q2079)
                               have q2172 := Oom.fuse_left _ _ _ _ _ _ q1966 q1345 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2173 := Oom.fuse_right _ _ _ _ _ _ q2172 q740 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2174 := Oom.fuse_cancel _ _ _ _ _ _ q2173 q759 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q2175 := Oom.fuse_both _ _ _ _ _ _ q2174 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                               have q2180 := fun (q2159 : Oom.Miss false q760 → False)
                                 (q2160 : Oom.Miss true q1996 → Oom.Miss true q1998 → Oom.Miss true q2161 → Oom.Miss true q1999 → Oom.Miss true q2102 → Oom.Miss true q2001 → Oom.Miss true q2003 → Oom.Miss true q2005 → False)
                                 (q2162 : Oom.Miss true q1996) (q2163 : Oom.Miss true q1998) (q2164 : Oom.Miss true q2132) (q2165 : Oom.Miss true q1999) (q2166 : Oom.Miss true q2102) (q2167 : Oom.Miss true q2001)
                                 (q2168 : Oom.Miss true q2003) (q2169 : Oom.Miss true q2005) => have q2178 := (fun (q2171 : Oom.Holds false q760) => have q2176 := (Oom.fuse_pos _ _ _ _ _ _ q2175 rfl rfl rfl true _ q2164 q2171 :);
                                 (q2160 q2162 q2163 q2176 q2165 q2166 q2167 q2168 q2169 :) :); (Oom.pivot _ _ (fun (q2170 : Oom.Miss false q760) => q2159 q2170) q2178 :)
                               let q2182 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q782 q2079)
                               have q2196 := Oom.fuse_left _ _ _ _ _ _ q2119 q712 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2197 := Oom.fuse_cancel _ _ _ _ _ _ q2196 q782 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2198 := Oom.fuse_both _ _ _ _ _ _ q2197 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                               have q2200 := Oom.fuse_left _ _ _ _ _ _ q2119 q759 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2201 := Oom.fuse_cancel _ _ _ _ _ _ q2200 q782 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2202 := Oom.fuse_both _ _ _ _ _ _ q2201 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                               have q2205 := fun (q2181 : Oom.Miss true q1996 → Oom.Miss true q1998 → Oom.Miss true q2161 → Oom.Miss true q1999 → Oom.Miss true q2102 → Oom.Miss true q2001 → Oom.Miss true q2003 → Oom.Miss true q2005 → Oom.Miss true q2182 → False)
                                 (q2183 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q782 (Oom.dot (Int.ofNat 1) q712 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q782
                                 (Oom.dot (Int.ofNat 1) q759 Oom.dotZ))) → False) (q2184 : Oom.Miss true q1996) (q2185 : Oom.Miss true q1998) (q2186 : Oom.Miss true q2161) (q2187 : Oom.Miss true q1999) (q2188 : Oom.Miss true q2102)
                                 (q2189 : Oom.Miss true q2001) (q2190 : Oom.Miss true q2003) (q2191 : Oom.Miss true q2005) => have q2194 := (fun (q2192 : Oom.Miss true q2182) =>
                                 q2181 q2184 q2185 q2186 q2187 q2188 q2189 q2190 q2191 q2192 :); have q2204 := (fun (q2195 : Oom.Holds true q2182) => have q2199 := (Oom.fuse_pos _ _ _ _ _ _ q2198 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) false _ q2188 q2195 :); have q2203 := (Oom.fuse_pos _ _ _ _ _ _ q2202 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2186 q2195 :); (q2183 q2199 q2203 :) :);
                                 (Oom.pivot _ _ q2194 q2204 :)
                               let q2207 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q809 q2079)
                               have q2222 := Oom.fuse_right _ _ _ _ _ _ q1520 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2223 := Oom.fuse_right _ _ _ _ _ _ q2222 q1345 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2224 := Oom.fuse_cancel _ _ _ _ _ _ q2223 q809 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2225 := Oom.fuse_both _ _ _ _ _ _ q2224 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
                               have q2228 := Oom.fuse_left _ _ _ _ _ _ q2119 q782 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2229 := Oom.fuse_cancel _ _ _ _ _ _ q2228 q809 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2230 := Oom.fuse_both _ _ _ _ _ _ q2229 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                               have q2233 := fun (q2206 : Oom.Miss true q1996 → Oom.Miss true q1998 → Oom.Miss true q2161 → Oom.Miss true q1999 → Oom.Miss true q2102 → Oom.Miss true q2001 → Oom.Miss true q2003 → Oom.Miss true q2005 → Oom.Miss true q2207 → False)
                                 (q2208 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q809 q144)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q809 (Oom.dot
                                 (Int.ofNat 1) q782 Oom.dotZ))) → False) (q2209 : Oom.Miss true q1996) (q2210 : Oom.Miss true q1998) (q2211 : Oom.Miss true q2161) (q2212 : Oom.Miss true q1999) (q2213 : Oom.Miss true q2102)
                                 (q2214 : Oom.Miss true q2001) (q2215 : Oom.Miss true q2003) (q2216 : Oom.Miss true q2005) (q2217 : Oom.Miss true q2182) => have q2220 := (fun (q2218 : Oom.Miss true q2207) =>
                                 q2206 q2209 q2210 q2211 q2212 q2213 q2214 q2215 q2216 q2218 :); have q2226 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 12) q1997 rfl q2210 :); have q2232 := (fun (q2221 : Oom.Holds true q2207) =>
                                 have q2227 := (Oom.fuse_pos _ _ _ _ _ _ q2225 rfl rfl rfl false _ q2226 q2221 :); have q2231 := (Oom.fuse_pos _ _ _ _ _ _ q2230 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) false _ q2217 q2221 :); (q2208 q2227 q2231 :) :); (Oom.pivot _ _ q2220 q2232 :)
                               let q2235 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q836 q1346)
                               have q2250 := Oom.fuse_right _ _ _ _ _ _ q1966 q1345 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2251 := Oom.fuse_left _ _ _ _ _ _ q2250 q809 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2252 := Oom.fuse_cancel _ _ _ _ _ _ q2251 q836 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2253 := Oom.fuse_both _ _ _ _ _ _ q2252 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                               have q2255 := Oom.fuse_right _ _ _ _ _ _ q49 q1345 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2256 := Oom.fuse_cancel _ _ _ _ _ _ q2255 q836 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2257 := Oom.fuse_both _ _ _ _ _ _ q2256 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) rfl
                               have q2260 := fun (q2234 : Oom.Miss true q1996 → Oom.Miss true q1998 → Oom.Miss true q2161 → Oom.Miss true q1999 → Oom.Miss true q2102 → Oom.Miss true q2235 → Oom.Miss true q2001 → Oom.Miss true q2003 → Oom.Miss true q2005 → False)
                                 (q2236 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q836 (Oom.dot (Int.ofNat 1) q809 q839))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q836 Oom.dotZ)) → False) (q2237 : Oom.Miss true q1996) (q2238 : Oom.Miss true q1998) (q2239 : Oom.Miss true q2161) (q2240 : Oom.Miss true q1999) (q2241 : Oom.Miss true q2102)
                                 (q2242 : Oom.Miss true q2001) (q2243 : Oom.Miss true q2003) (q2244 : Oom.Miss true q2005) (q2245 : Oom.Miss true q2207) => have q2248 := (fun (q2246 : Oom.Miss true q2235) =>
                                 q2234 q2237 q2238 q2239 q2240 q2241 q2246 q2242 q2243 q2244 :); have q2259 := (fun (q2249 : Oom.Holds true q2235) => have q2254 := (Oom.fuse_pos _ _ _ _ _ _ q2253 rfl rfl rfl false _ q2245 q2249 :);
                                 have q2258 := (Oom.fuse_pos _ _ _ _ _ _ q2257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2237 q2249 :); (q2236 q2254 q2258 :) :); (Oom.pivot _ _ q2248 q2259 :)
                               let q2263 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q862 q1346)
                               have q2275 := Oom.fuse_left _ _ _ _ _ _ q49 q1345 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2276 := Oom.fuse_right _ _ _ _ _ _ q2275 q836 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2277 := Oom.fuse_cancel _ _ _ _ _ _ q2276 q862 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q2278 := Oom.fuse_both _ _ _ _ _ _ q2277 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                               have q2283 := fun (q2261 : Oom.Miss false q864 → False)
                                 (q2262 : Oom.Miss true q1996 → Oom.Miss true q1998 → Oom.Miss true q2161 → Oom.Miss true q1999 → Oom.Miss true q2102 → Oom.Miss true q2263 → Oom.Miss true q2001 → Oom.Miss true q2003 → Oom.Miss true q2005 → False)
                                 (q2264 : Oom.Miss true q1996) (q2265 : Oom.Miss true q1998) (q2266 : Oom.Miss true q2161) (q2267 : Oom.Miss true q1999) (q2268 : Oom.Miss true q2102) (q2269 : Oom.Miss true q2235)
                                 (q2270 : Oom.Miss true q2001) (q2271 : Oom.Miss true q2003) (q2272 : Oom.Miss true q2005) => have q2281 := (fun (q2274 : Oom.Holds false q864) =>
                                 have q2279 := (Oom.fuse_pos _ _ _ _ _ _ q2278 rfl rfl rfl true _ q2269 q2274 :); (q2262 q2264 q2265 q2266 q2267 q2268 q2279 q2270 q2271 q2272 :) :);
                                 (Oom.pivot _ _ (fun (q2273 : Oom.Miss false q864) => q2261 q2273) q2281 :)
                               have q2298 := Oom.fuse_left _ _ _ _ _ _ q496 q1345 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2299 := Oom.fuse_cancel _ _ _ _ _ _ q2298 (Oom.L 65536) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q2300 := Oom.fuse_both _ _ _ _ _ _ q2299 Oom.dotU (Int.ofNat 3) (Int.ofNat 16) (Int.ofNat 19) rfl
                               have q2302 := Oom.fuse_left _ _ _ _ _ _ q1960 q1345 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2303 := Oom.fuse_cancel _ _ _ _ _ _ q2302 (Oom.L 65536) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q2304 := Oom.fuse_both _ _ _ _ _ _ q2303 Oom.dotU (Int.ofNat 3) (Int.ofNat 16) (Int.ofNat 19) rfl
                               have q2308 := fun (q2284 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ)) → False)
                                 (q2285 : Oom.Miss true q1996 → Oom.Miss true q1998 → Oom.Miss true q2161 → Oom.Miss true q1999 → Oom.Miss true q2102 → Oom.Miss true q2263 → Oom.Miss true q2001 → Oom.Miss true (Oom.dot
                                 (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) q2002)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) q2004)) → False) (q2286 : Oom.Miss true q1996)
                                 (q2287 : Oom.Miss true q1998) (q2288 : Oom.Miss true q2161) (q2289 : Oom.Miss true q1999) (q2290 : Oom.Miss true q2102) (q2291 : Oom.Miss true q2263) (q2292 : Oom.Miss true q2001)
                                 (q2293 : Oom.Miss true q2003) (q2294 : Oom.Miss true q2005) => have q2296 := (fun (q2295 : Oom.Miss false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ))) =>
                                 q2284 q2295 :); have q2307 := (fun (q2297 : Oom.Holds false (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 65536) Oom.dotZ))) => have q2301 := (Oom.fuse_pos _ _ _ _ _ _ q2300
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2293 q2297 :); have q2305 := (Oom.fuse_pos _ _ _ _ _ _ q2304 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) true _ q2294 q2297 :); (q2285 q2286 q2287 q2288 q2289 q2290 q2291 q2292 q2301 q2305 :) :); (Oom.pivot _ _ q2296 q2307 :)
                               let q2310 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q929 (Oom.dot (Int.ofNat 1) (Oom.L 65536) q2000))
                               have q2325 := Oom.fuse_right _ _ _ _ _ _ q944 q1345 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2326 := Oom.fuse_right _ _ _ _ _ _ q2325 (Oom.L 65536) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2327 := Oom.fuse_cancel _ _ _ _ _ _ q2326 q929 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2328 := Oom.fuse_both _ _ _ _ _ _ q2327 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                               have q2330 := Oom.fuse_left _ _ _ _ _ _ q951 q426 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2331 := Oom.fuse_right _ _ _ _ _ _ q2330 q1345 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2332 := Oom.fuse_right _ _ _ _ _ _ q2331 (Oom.L 65536) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2333 := Oom.fuse_cancel _ _ _ _ _ _ q2332 q929 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2334 := Oom.fuse_both _ _ _ _ _ _ q2333 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
                               have q2337 := fun (q2309 : Oom.Miss true q1996 → Oom.Miss true q1998 → Oom.Miss true q2161 → Oom.Miss true q1999 → Oom.Miss true q2102 → Oom.Miss true q2263 → Oom.Miss true q2310 → Oom.Miss true q2001 → False)
                                 (q2311 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q929 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q929 q534)) → False) (q2312 : Oom.Miss true q1996) (q2313 : Oom.Miss true q1998) (q2314 : Oom.Miss true q2161) (q2315 : Oom.Miss true q1999) (q2316 : Oom.Miss true q2102)
                                 (q2317 : Oom.Miss true q2263) (q2318 : Oom.Miss true q2001) (q2319 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) q2002))) (q2320 : Oom.Miss true (Oom.dot
                                 (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 65536) q2004))) => have q2323 := (fun (q2321 : Oom.Miss true q2310) => q2309 q2312 q2313 q2314 q2315 q2316 q2317 q2321 q2318 :); have q2336 := (fun
                                 (q2324 : Oom.Holds true q2310) => have q2329 := (Oom.fuse_pos _ _ _ _ _ _ q2328 rfl rfl rfl false _ q2319 q2324 :); have q2335 := (Oom.fuse_pos _ _ _ _ _ _ q2334 rfl rfl rfl false _ q2320 q2324 :);
                                 (q2311 q2329 q2335 :) :); (Oom.pivot _ _ q2323 q2336 :)
                               let q2339 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q962 q2000)
                               have q2352 := Oom.fuse_right _ _ _ _ _ _ q951 q1345 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2353 := Oom.fuse_left _ _ _ _ _ _ q2352 (Oom.L 65536) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2354 := Oom.fuse_left _ _ _ _ _ _ q2353 q929 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2355 := Oom.fuse_cancel _ _ _ _ _ _ q2354 q962 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                               have q2356 := Oom.fuse_both _ _ _ _ _ _ q2355 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) rfl
                               have q2360 := fun (q2338 : Oom.Miss true q1996 → Oom.Miss true q1998 → Oom.Miss true q2161 → Oom.Miss true q1999 → Oom.Miss true q2102 → Oom.Miss true q2263 → Oom.Miss true q2339 → False)
                                 (q2340 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q962 (Oom.dot (Int.ofNat 1) q929 (Oom.dot (Int.ofNat 1) (Oom.L 65536) Oom.dotZ)))) → Oom.Miss false (Oom.dot
                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q962 Oom.dotZ)) → False) (q2341 : Oom.Miss true q1996) (q2342 : Oom.Miss true q1998) (q2343 : Oom.Miss true q2161) (q2344 : Oom.Miss true q1999)
                                 (q2345 : Oom.Miss true q2102) (q2346 : Oom.Miss true q2263) (q2347 : Oom.Miss true q2310) (q2348 : Oom.Miss true q2001) => have q2350 := (fun (q2349 : Oom.Miss true q2339) =>
                                 q2338 q2341 q2342 q2343 q2344 q2345 q2346 q2349 :); have q2359 := (fun (q2351 : Oom.Holds true q2339) => have q2357 := (Oom.fuse_pos _ _ _ _ _ _ q2356 rfl rfl rfl false _ q2347 q2351 :); (q2340 q2357
                                 (@Oom.fuse_pos _ _ _ _ q2339 q2001 (@Oom.fuse_both _ _ _ _ _ q2000 (@Oom.fuse_cancel _ _ _ _ q2000 q2000 q2352 q962 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2348 q2351) :) :); (Oom.pivot _ _ q2350 q2359 :)
                               let q2362 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q985 q1346)
                               have q2374 := Oom.fuse_right _ _ _ _ _ _ q346 q1345 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2375 := Oom.fuse_left _ _ _ _ _ _ q2374 q962 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2376 := Oom.fuse_cancel _ _ _ _ _ _ q2375 q985 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2377 := Oom.fuse_both _ _ _ _ _ _ q2376 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                               have q2381 := fun (q2361 : Oom.Miss true q1996 → Oom.Miss true q1998 → Oom.Miss true q2161 → Oom.Miss true q1999 → Oom.Miss true q2102 → Oom.Miss true q2263 → Oom.Miss true q2362 → False)
                                 (q2363 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q985 (Oom.dot (Int.ofNat 1) q962 q39))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q985 Oom.dotZ)) → False) (q2364 : Oom.Miss true q1996) (q2365 : Oom.Miss true q1998) (q2366 : Oom.Miss true q2161) (q2367 : Oom.Miss true q1999) (q2368 : Oom.Miss true q2102)
                                 (q2369 : Oom.Miss true q2263) (q2370 : Oom.Miss true q2339) => have q2372 := (fun (q2371 : Oom.Miss true q2362) => q2361 q2364 q2365 q2366 q2367 q2368 q2369 q2371 :); have q2380 := (fun
                                 (q2373 : Oom.Holds true q2362) => have q2378 := (Oom.fuse_pos _ _ _ _ _ _ q2377 rfl rfl rfl false _ q2370 q2373 :); (q2363 q2378 (@Oom.fuse_pos _ _ _ _ q2362 q1996 (@Oom.fuse_both _ _ _ _ _ q1346
                                 (@Oom.fuse_cancel _ _ _ _ q1346 q1346 q2255 q985 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2364 q2373) :) :);
                                 (Oom.pivot _ _ q2372 q2380 :)
                               let q2383 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1006 q1346)
                               have q2395 := Oom.fuse_left _ _ _ _ _ _ q2255 q862 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2396 := Oom.fuse_cancel _ _ _ _ _ _ q2395 q1006 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2397 := Oom.fuse_both _ _ _ _ _ _ q2396 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                               have q2399 := Oom.fuse_left _ _ _ _ _ _ q2255 q985 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2400 := Oom.fuse_cancel _ _ _ _ _ _ q2399 q1006 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2401 := Oom.fuse_both _ _ _ _ _ _ q2400 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                               have q2404 := fun (q2382 : Oom.Miss true q2383 → Oom.Miss true q1996 → Oom.Miss true q1998 → Oom.Miss true q2161 → Oom.Miss true q1999 → Oom.Miss true q2102 → False) (q2384 : Oom.Miss false (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1006 (Oom.dot (Int.ofNat 1) q862 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1006 (Oom.dot
                                 (Int.ofNat 1) q985 Oom.dotZ))) → False) (q2385 : Oom.Miss true q1996) (q2386 : Oom.Miss true q1998) (q2387 : Oom.Miss true q2161) (q2388 : Oom.Miss true q1999) (q2389 : Oom.Miss true q2102)
                                 (q2390 : Oom.Miss true q2263) (q2391 : Oom.Miss true q2362) => have q2393 := (fun (q2392 : Oom.Miss true q2383) => q2382 q2392 q2385 q2386 q2387 q2388 q2389 :); have q2403 := (fun
                                 (q2394 : Oom.Holds true q2383) => have q2398 := (Oom.fuse_pos _ _ _ _ _ _ q2397 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2390 q2394 :);
                                 have q2402 := (Oom.fuse_pos _ _ _ _ _ _ q2401 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2391 q2394 :); (q2384 q2398 q2402 :) :); (Oom.pivot _ _ q2393 q2403 :)
                               let q2407 := Oom.dot (Int.ofNat 1) q1030 q2079
                               let q2408 := Oom.dot (Int.ofNat 5) Oom.dotU q2407
                               have q2418 := Oom.fuse_right _ _ _ _ _ _ q49 q90 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2419 := Oom.fuse_left _ _ _ _ _ _ q2418 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2420 := Oom.fuse_left _ _ _ _ _ _ q2419 q1345 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2421 := Oom.fuse_cancel _ _ _ _ _ _ q2420 q1030 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q2422 := Oom.fuse_both _ _ _ _ _ _ q2421 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
                               have q2425 := fun (q2405 : Oom.Miss false q1031 → False) (q2406 : Oom.Miss true q2383 → Oom.Miss true q1996 → Oom.Miss true q1998 → Oom.Miss true q2161 → Oom.Miss true q2408 → Oom.Miss true q2102 → False)
                                 (q2409 : Oom.Miss true q2383) (q2410 : Oom.Miss true q1996) (q2411 : Oom.Miss true q1998) (q2412 : Oom.Miss true q2161) (q2413 : Oom.Miss true q1999) (q2414 : Oom.Miss true q2102) => have q2416 := (fun
                                 (q2415 : Oom.Miss false q1031) => q2405 q2415 :); have q2424 := (fun (q2417 : Oom.Holds false q1031) => have q2423 := (Oom.fuse_pos _ _ _ _ _ _ q2422 rfl rfl rfl true _ q2413 q2417 :);
                                 (q2406 q2409 q2410 q2411 q2412 q2423 q2414 :) :); (Oom.pivot _ _ q2416 q2424 :)
                               let q2427 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1054 q2079)
                               have q2439 := Oom.fuse_left _ _ _ _ _ _ q2119 q1030 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2440 := Oom.fuse_cancel _ _ _ _ _ _ q2439 q1054 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2441 := Oom.fuse_both _ _ _ _ _ _ q2440 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                               have q2445 := fun (q2426 : Oom.Miss true q2383 → Oom.Miss true q1996 → Oom.Miss true q1998 → Oom.Miss true q2161 → Oom.Miss true q2408 → Oom.Miss true q2427 → False) (q2428 : Oom.Miss false (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1054 (Oom.dot (Int.ofNat 1) q712 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1054 (Oom.dot
                                 (Int.ofNat 1) q1030 Oom.dotZ))) → False) (q2429 : Oom.Miss true q2383) (q2430 : Oom.Miss true q1996) (q2431 : Oom.Miss true q1998) (q2432 : Oom.Miss true q2161) (q2433 : Oom.Miss true q2408)
                                 (q2434 : Oom.Miss true q2102) => have q2436 := (fun (q2435 : Oom.Miss true q2427) => q2426 q2429 q2430 q2431 q2432 q2433 q2435 :); have q2438 := (Oom.weaken true true (Int.ofNat 4)
                                 (Int.ofNat 5) q2407 rfl q2433 :); have q2444 := (fun (q2437 : Oom.Holds true q2427) => have q2442 := (Oom.fuse_pos _ _ _ _ _ _ q2441 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) false _ q2438 q2437 :); (q2428 (@Oom.fuse_pos _ _ _ _ q2427 q2102 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q2079 _ q2196 q1054 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                                 (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2434 q2437) q2442 :) :); (Oom.pivot _ _ q2436 q2444 :)
                               let q2447 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1076 q2079)
                               have q2458 := Oom.fuse_left _ _ _ _ _ _ q2119 q1054 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2459 := Oom.fuse_cancel _ _ _ _ _ _ q2458 q1076 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2460 := Oom.fuse_both _ _ _ _ _ _ q2459 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                               have q2463 := Oom.fuse_cancel _ _ _ _ _ _ q2223 q1076 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2464 := Oom.fuse_both _ _ _ _ _ _ q2463 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
                               have q2467 := fun (q2446 : Oom.Miss true q2383 → Oom.Miss true q1996 → Oom.Miss true q1998 → Oom.Miss true q2161 → Oom.Miss true q2408 → Oom.Miss true q2447 → False) (q2448 : Oom.Miss false (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1076 q144)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1076 (Oom.dot (Int.ofNat 1) q1054 Oom.dotZ))) → False)
                                 (q2449 : Oom.Miss true q2383) (q2450 : Oom.Miss true q1996) (q2451 : Oom.Miss true q1998) (q2452 : Oom.Miss true q2161) (q2453 : Oom.Miss true q2408) (q2454 : Oom.Miss true q2427) => have q2456 := (fun
                                 (q2455 : Oom.Miss true q2447) => q2446 q2449 q2450 q2451 q2452 q2453 q2455 :); have q2462 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 12) q1997 rfl q2451 :); have q2466 := (fun
                                 (q2457 : Oom.Holds true q2447) => have q2461 := (Oom.fuse_pos _ _ _ _ _ _ q2460 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2454 q2457 :);
                                 have q2465 := (Oom.fuse_pos _ _ _ _ _ _ q2464 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2462 q2457 :); (q2448 q2465 q2461 :) :); (Oom.pivot _ _ q2456 q2466 :)
                               let q2469 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1099 q1346)
                               have q2480 := Oom.fuse_left _ _ _ _ _ _ q2250 q1076 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2481 := Oom.fuse_cancel _ _ _ _ _ _ q2480 q1099 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2482 := Oom.fuse_both _ _ _ _ _ _ q2481 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                               have q2486 := fun (q2468 : Oom.Miss true q2383 → Oom.Miss true q2469 → Oom.Miss true q1996 → Oom.Miss true q1998 → Oom.Miss true q2161 → Oom.Miss true q2408 → False) (q2470 : Oom.Miss false (Oom.dot
                                 (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1099 (Oom.dot (Int.ofNat 1) q1076 q839))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1099 Oom.dotZ)) → False)
                                 (q2471 : Oom.Miss true q2383) (q2472 : Oom.Miss true q1996) (q2473 : Oom.Miss true q1998) (q2474 : Oom.Miss true q2161) (q2475 : Oom.Miss true q2408) (q2476 : Oom.Miss true q2447) => have q2478 := (fun
                                 (q2477 : Oom.Miss true q2469) => q2468 q2471 q2477 q2472 q2473 q2474 q2475 :); have q2485 := (fun (q2479 : Oom.Holds true q2469) => have q2483 := (Oom.fuse_pos _ _ _ _ _ _ q2482 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2476 q2479 :); (q2470 q2483 (@Oom.fuse_pos _ _ _ _ q2469 q1996 (@Oom.fuse_both _ _ _ _ _ q1346 (@Oom.fuse_cancel _ _ _ _ q1346 q1346 q2255 q1099 _ _
                                 (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2472 q2479) :) :); (Oom.pivot _ _ q2478 q2485 :)
                               let q2489 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1119 q1346)
                               have q2499 := Oom.fuse_right _ _ _ _ _ _ q2275 q1099 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2500 := Oom.fuse_cancel _ _ _ _ _ _ q2499 q1119 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q2501 := Oom.fuse_both _ _ _ _ _ _ q2500 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                               have q2504 := fun (q2487 : Oom.Miss false q1121 → False) (q2488 : Oom.Miss true q2383 → Oom.Miss true q2489 → Oom.Miss true q1996 → Oom.Miss true q1998 → Oom.Miss true q2161 → Oom.Miss true q2408 → False)
                                 (q2490 : Oom.Miss true q2383) (q2491 : Oom.Miss true q2469) (q2492 : Oom.Miss true q1996) (q2493 : Oom.Miss true q1998) (q2494 : Oom.Miss true q2161) (q2495 : Oom.Miss true q2408) => have q2497 := (fun
                                 (q2496 : Oom.Miss false q1121) => q2487 q2496 :); have q2503 := (fun (q2498 : Oom.Holds false q1121) => have q2502 := (Oom.fuse_pos _ _ _ _ _ _ q2501 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) true _ q2491 q2498 :); (q2488 q2490 q2502 q2492 q2493 q2494 q2495 :) :); (Oom.pivot _ _ q2497 q2503 :)
                               let q2507 := Oom.dot (Int.ofNat 3) Oom.dotU q1997
                               have q2518 := Oom.fuse_right _ _ _ _ _ _ q49 q143 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2519 := Oom.fuse_left _ _ _ _ _ _ q2518 q206 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2520 := Oom.fuse_left _ _ _ _ _ _ q2519 q1345 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2521 := Oom.fuse_cancel _ _ _ _ _ _ q2520 q1163 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q2522 := Oom.fuse_both _ _ _ _ _ _ q2521 Oom.dotU (Int.ofNat 5) (Int.ofNat 7) (Int.ofNat 12) rfl
                               have q2525 := fun (q2505 : Oom.Miss false q1164 → False) (q2506 : Oom.Miss true q2383 → Oom.Miss true q2489 → Oom.Miss true q1996 → Oom.Miss true q2507 → Oom.Miss true q2161 → Oom.Miss true (Oom.dot
                                 (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1163 q2079)) → Oom.Miss true q2408 → False) (q2508 : Oom.Miss true q2383) (q2509 : Oom.Miss true q2489) (q2510 : Oom.Miss true q1996)
                                 (q2511 : Oom.Miss true q1998) (q2512 : Oom.Miss true q2161) (q2513 : Oom.Miss true q2408) => have q2515 := (fun (q2514 : Oom.Miss false q1164) => q2505 q2514 :); have q2517 := (Oom.weaken true true
                                 (Int.ofNat 3) (Int.ofNat 12) q1997 rfl q2511 :); have q2524 := (fun (q2516 : Oom.Holds false q1164) => have q2523 := (Oom.fuse_pos _ _ _ _ _ _ q2522 rfl rfl rfl true _ q2511 q2516 :);
                                 (q2506 q2508 q2509 q2510 q2517 q2512 q2523 q2513 :) :); (Oom.pivot _ _ q2515 q2524 :)
                               let q2527 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1211 q2079)
                               have q2539 := Oom.fuse_left _ _ _ _ _ _ q2119 q1163 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2540 := Oom.fuse_cancel _ _ _ _ _ _ q2539 q1211 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2541 := Oom.fuse_both _ _ _ _ _ _ q2540 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q2545 := fun (q2526 : Oom.Miss true q2383 → Oom.Miss true q2489 → Oom.Miss true q1996 → Oom.Miss true q2507 → Oom.Miss true q2527 → Oom.Miss true q2161 → False) (q2528 : Oom.Miss false (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1211 (Oom.dot (Int.ofNat 1) q1163 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1211 (Oom.dot
                                 (Int.ofNat 1) q1030 Oom.dotZ))) → False) (q2529 : Oom.Miss true q2383) (q2530 : Oom.Miss true q2489) (q2531 : Oom.Miss true q1996) (q2532 : Oom.Miss true q2507) (q2533 : Oom.Miss true q2161)
                                 (q2534 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1163 q2079))) (q2535 : Oom.Miss true q2408) => have q2537 := (fun (q2536 : Oom.Miss true q2527) =>
                                 q2526 q2529 q2530 q2531 q2532 q2536 q2533 :); have q2544 := (fun (q2538 : Oom.Holds true q2527) => have q2542 := (Oom.fuse_pos _ _ _ _ _ _ q2541 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) false _ q2534 q2538 :); (q2528 q2542 (@Oom.fuse_pos _ _ _ _ q2527 q2408 (@Oom.fuse_both _ _ _ _ _ q2407 (@Oom.fuse_cancel _ _ _ _ q2079 q2407 q2439 q1211 _ _ (@Eq.refl ℤ
                                 (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 5))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2535 q2538) :) :); (Oom.pivot _ _ q2537 q2544 :)
                               let q2547 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1232 q2079)
                               have q2558 := Oom.fuse_left _ _ _ _ _ _ q2119 q1211 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2559 := Oom.fuse_cancel _ _ _ _ _ _ q2558 q1232 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2560 := Oom.fuse_both _ _ _ _ _ _ q2559 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                               have q2564 := fun (q2546 : Oom.Miss true q2383 → Oom.Miss true q2489 → Oom.Miss true q1996 → Oom.Miss true q2507 → Oom.Miss true q2547 → False) (q2548 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1232 (Oom.dot (Int.ofNat 1) q1211 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1232 (Oom.dot (Int.ofNat 1) q759 Oom.dotZ))) → False)
                                 (q2549 : Oom.Miss true q2383) (q2550 : Oom.Miss true q2489) (q2551 : Oom.Miss true q1996) (q2552 : Oom.Miss true q2507) (q2553 : Oom.Miss true q2527) (q2554 : Oom.Miss true q2161) => have q2556 := (fun
                                 (q2555 : Oom.Miss true q2547) => q2546 q2549 q2550 q2551 q2552 q2555 :); have q2563 := (fun (q2557 : Oom.Holds true q2547) => have q2561 := (Oom.fuse_pos _ _ _ _ _ _ q2560 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2553 q2557 :); (q2548 q2561 (@Oom.fuse_pos _ _ _ _ q2547 q2161 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q2079 _ q2200 q1232 _ _ (@Eq.refl ℤ
                                 (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2554 q2557) :) :); (Oom.pivot _ _ q2556 q2563 :)
                               let q2566 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1253 q2079)
                               have q2576 := Oom.fuse_left _ _ _ _ _ _ q2119 q1232 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2577 := Oom.fuse_cancel _ _ _ _ _ _ q2576 q1253 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2578 := Oom.fuse_both _ _ _ _ _ _ q2577 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                               have q2582 := fun (q2565 : Oom.Miss true q2383 → Oom.Miss true q2489 → Oom.Miss true q2566 → Oom.Miss true q1996 → False) (q2567 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1253 q144)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1253 (Oom.dot (Int.ofNat 1) q1232 Oom.dotZ))) → False) (q2568 : Oom.Miss true q2383)
                                 (q2569 : Oom.Miss true q2489) (q2570 : Oom.Miss true q1996) (q2571 : Oom.Miss true q2507) (q2572 : Oom.Miss true q2547) => have q2574 := (fun (q2573 : Oom.Miss true q2566) =>
                                 q2565 q2568 q2569 q2573 q2570 :); have q2581 := (fun (q2575 : Oom.Holds true q2566) => have q2579 := (Oom.fuse_pos _ _ _ _ _ _ q2578 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) false _ q2572 q2575 :); (q2567 (@Oom.fuse_pos _ _ _ _ q2566 q2507 (@Oom.fuse_both _ _ _ _ _ q1997 (@Oom.fuse_cancel _ _ _ q144 q2079 q1997 q2223 q1253 _ _ (@Eq.refl ℤ
                                 (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2571 q2575) q2579 :) :); (Oom.pivot _ _ q2574 q2581 :)
                               let q2584 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1272 q1346)
                               have q2593 := Oom.fuse_left _ _ _ _ _ _ q2250 q1253 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2594 := Oom.fuse_cancel _ _ _ _ _ _ q2593 q1272 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2595 := Oom.fuse_both _ _ _ _ _ _ q2594 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                               have q2599 := fun (q2583 : Oom.Miss true q2383 → Oom.Miss true q2489 → Oom.Miss true q2584 → False) (q2585 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1272 (Oom.dot
                                 (Int.ofNat 1) q1253 q839))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1272 Oom.dotZ)) → False) (q2586 : Oom.Miss true q2383) (q2587 : Oom.Miss true q2489)
                                 (q2588 : Oom.Miss true q2566) (q2589 : Oom.Miss true q1996) => have q2591 := (fun (q2590 : Oom.Miss true q2584) => q2583 q2586 q2587 q2590 :); have q2598 := (fun (q2592 : Oom.Holds true q2584) =>
                                 have q2596 := (Oom.fuse_pos _ _ _ _ _ _ q2595 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2588 q2592 :); (q2585 q2596 (@Oom.fuse_pos _ _ _ _ q2584 q1996
                                 (@Oom.fuse_both _ _ _ _ _ q1346 (@Oom.fuse_cancel _ _ _ _ q1346 q1346 q2255 q1272 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) _ _ q2589 q2592) :) :); (Oom.pivot _ _ q2591 q2598 :)
                               have q2608 := Oom.fuse_right _ _ _ _ _ _ q2275 q1272 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2609 := Oom.fuse_cancel _ _ _ _ _ _ q2608 q1290 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q2610 := Oom.fuse_both _ _ _ _ _ _ q2609 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                               have q2613 := fun (q2600 : Oom.Miss false q1291 → False) (q2601 : Oom.Miss true q2383 → Oom.Miss true q2489 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1290 q1346)) → False)
                                 (q2602 : Oom.Miss true q2383) (q2603 : Oom.Miss true q2489) (q2604 : Oom.Miss true q2584) => have q2606 := (fun (q2605 : Oom.Miss false q1291) => q2600 q2605 :); have q2612 := (fun
                                 (q2607 : Oom.Holds false q1291) => have q2611 := (Oom.fuse_pos _ _ _ _ _ _ q2610 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2604 q2607 :); (q2601 q2602 q2603 q2611 :) :);
                                 (Oom.pivot _ _ q2606 q2612 :)
                               let q2615 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1306 q1346)
                               have q2623 := Oom.fuse_left _ _ _ _ _ _ q2255 q1119 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2624 := Oom.fuse_cancel _ _ _ _ _ _ q2623 q1306 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2625 := Oom.fuse_both _ _ _ _ _ _ q2624 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                               have q2627 := Oom.fuse_left _ _ _ _ _ _ q2255 q1290 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2628 := Oom.fuse_cancel _ _ _ _ _ _ q2627 q1306 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2629 := Oom.fuse_both _ _ _ _ _ _ q2628 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                               have q2632 := fun (q2614 : Oom.Miss true q2383 → Oom.Miss true q2615 → False) (q2616 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1306 (Oom.dot
                                 (Int.ofNat 1) q1119 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1306 (Oom.dot (Int.ofNat 1) q1290 Oom.dotZ))) → False) (q2617 : Oom.Miss true q2383)
                                 (q2618 : Oom.Miss true q2489) (q2619 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1290 q1346))) => have q2621 := (fun (q2620 : Oom.Miss true q2615) => q2614 q2617 q2620 :);
                                 have q2631 := (fun (q2622 : Oom.Holds true q2615) => have q2626 := (Oom.fuse_pos _ _ _ _ _ _ q2625 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2618 q2622 :);
                                 have q2630 := (Oom.fuse_pos _ _ _ _ _ _ q2629 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2619 q2622 :); (q2616 q2626 q2630 :) :); (Oom.pivot _ _ q2621 q2631 :)
                               have q2639 := Oom.fuse_left _ _ _ _ _ _ q2255 q1006 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2640 := Oom.fuse_cancel _ _ _ _ _ _ q2639 q1326 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2641 := Oom.fuse_both _ _ _ _ _ _ q2640 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q2643 := Oom.fuse_left _ _ _ _ _ _ q2255 q1306 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2644 := Oom.fuse_cancel _ _ _ _ _ _ q2643 q1326 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2645 := Oom.fuse_both _ _ _ _ _ _ q2644 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q2649 := fun (q2633 : Oom.Miss true q1347 → False) (q2634 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1326 (Oom.dot (Int.ofNat 1) q1006 Oom.dotZ))) → Oom.Miss false (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1326 (Oom.dot (Int.ofNat 1) q1306 Oom.dotZ))) → False) (q2635 : Oom.Miss true q2383) (q2636 : Oom.Miss true q2615) => have q2647 := (fun
                                 (q2638 : Oom.Holds true q1347) => have q2642 := (Oom.fuse_pos _ _ _ _ _ _ q2641 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2635 q2638 :);
                                 have q2646 := (Oom.fuse_pos _ _ _ _ _ _ q2645 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2636 q2638 :); (q2634 q2642 q2646 :) :);
                                 (Oom.pivot _ _ (fun (q2637 : Oom.Miss true q1347) => q2633 q2637) q2647 :)
                               let q2669 := Oom.dot (Int.ofNat 1) q594 q519
                               let q2670 := Oom.dot (Int.negSucc 26) Oom.dotU q2669
                               have q2686 := Oom.fuse_right _ _ _ _ _ _ q49 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2687 := Oom.fuse_cancel _ _ _ _ _ _ q2686 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2688 := Oom.fuse_both _ _ _ _ _ _ q2687 Oom.dotU (Int.negSucc 0) (Int.negSucc 26) (Int.negSucc 27) rfl
                               have q2691 := Oom.fuse_right _ _ _ _ _ _ q1514 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2692 := Oom.fuse_cancel _ _ _ _ _ _ q2691 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2693 := Oom.fuse_both _ _ _ _ _ _ q2692 Oom.dotU (Int.negSucc 0) (Int.negSucc 26) (Int.negSucc 27) rfl
                               have q2696 := Oom.fuse_right _ _ _ _ _ _ q1520 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2697 := Oom.fuse_cancel _ _ _ _ _ _ q2696 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2698 := Oom.fuse_both _ _ _ _ _ _ q2697 Oom.dotU (Int.negSucc 19) (Int.negSucc 26) (Int.negSucc 46) rfl
                               have q2701 := Oom.fuse_right _ _ _ _ _ _ q164 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2702 := Oom.fuse_cancel _ _ _ _ _ _ q2701 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2703 := Oom.fuse_both _ _ _ _ _ _ q2702 Oom.dotU (Int.negSucc 26) (Int.negSucc 26) (Int.negSucc 53) rfl
                               have q2706 := Oom.fuse_right _ _ _ _ _ _ q1529 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2707 := Oom.fuse_cancel _ _ _ _ _ _ q2706 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2708 := Oom.fuse_both _ _ _ _ _ _ q2707 Oom.dotU (Int.negSucc 30) (Int.negSucc 26) (Int.negSucc 57) rfl
                               have q2711 := Oom.fuse_right _ _ _ _ _ _ q1534 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2712 := Oom.fuse_cancel _ _ _ _ _ _ q2711 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2713 := Oom.fuse_both _ _ _ _ _ _ q2712 Oom.dotU (Int.negSucc 12) (Int.negSucc 26) (Int.negSucc 39) rfl
                               have q2716 := Oom.fuse_right _ _ _ _ _ _ q1539 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2717 := Oom.fuse_cancel _ _ _ _ _ _ q2716 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2718 := Oom.fuse_both _ _ _ _ _ _ q2717 Oom.dotU (Int.negSucc 12) (Int.negSucc 26) (Int.negSucc 39) rfl
                               have q2721 := Oom.fuse_right _ _ _ _ _ _ q1544 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2722 := Oom.fuse_cancel _ _ _ _ _ _ q2721 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2723 := Oom.fuse_both _ _ _ _ _ _ q2722 Oom.dotU (Int.negSucc 26) (Int.negSucc 26) (Int.negSucc 53) rfl
                               have q2726 := Oom.fuse_right _ _ _ _ _ _ q50 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2727 := Oom.fuse_cancel _ _ _ _ _ _ q2726 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2728 := Oom.fuse_both _ _ _ _ _ _ q2727 Oom.dotU (Int.negSucc 26) (Int.negSucc 26) (Int.negSucc 53) rfl
                               have q2731 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 54)
                               have q2732 := Oom.fuse_cancel _ _ _ _ _ _ q2731 (Oom.L k) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q2733 := Oom.fuse_cancel _ _ _ _ _ _ q2732 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2734 := Oom.fuse_both _ _ _ _ _ _ q2733 Oom.dotU (Int.negSucc 26) (Int.negSucc 26) (Int.negSucc 0) rfl
                               have q2738 := fun (q2668 : Oom.Miss false q257 → Oom.Miss false q520 → Oom.Miss false q522 → Oom.Miss true q524 → Oom.Miss true q526 → Oom.Miss true q528 → Oom.Miss true q530 → Oom.Miss true q533 → Oom.Miss true q536 → Oom.Miss true q538 → Oom.Miss true q2670 → False)
                                 (q2671 : Oom.Miss false q257 → Oom.Miss false q597 → Oom.Miss false q599 → Oom.Miss true (Oom.dot (Int.negSucc 19) Oom.dotU q600) → Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU q601) → Oom.Miss true
                                 (Oom.dot (Int.negSucc 30) Oom.dotU q602) → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q603) → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q604) → Oom.Miss true (Oom.dot
                                 (Int.negSucc 26) Oom.dotU q605) → Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU q606) → Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU q608) → False) (q2672 : Oom.Miss false q257)
                                 (q2673 : Oom.Miss false q520) (q2674 : Oom.Miss false q522) (q2675 : Oom.Miss true q524) (q2676 : Oom.Miss true q526) (q2677 : Oom.Miss true q528) (q2678 : Oom.Miss true q530) (q2679 : Oom.Miss true q533)
                                 (q2680 : Oom.Miss true q536) (q2681 : Oom.Miss true q538) => have q2684 := (fun (q2682 : Oom.Miss true q2670) => q2668 q2672 q2673 q2674 q2675 q2676 q2677 q2678 q2679 q2680 q2681 q2682 :);
                                 have q2689 := (Oom.weaken true false (Int.negSucc 27) (Int.negSucc 0) q519 rfl q2673 :); have q2694 := (Oom.weaken true false (Int.negSucc 27) (Int.negSucc 0) q521 rfl q2674 :);
                                 have q2699 := (Oom.weaken true true (Int.negSucc 46) (Int.negSucc 19) q523 rfl q2675 :); have q2704 := (Oom.weaken true true (Int.negSucc 53) (Int.negSucc 26) q525 rfl q2676 :);
                                 have q2709 := (Oom.weaken true true (Int.negSucc 57) (Int.negSucc 30) q527 rfl q2677 :); have q2714 := (Oom.weaken true true (Int.negSucc 39) (Int.negSucc 12) q529 rfl q2678 :);
                                 have q2719 := (Oom.weaken true true (Int.negSucc 39) (Int.negSucc 12) q532 rfl q2679 :); have q2724 := (Oom.weaken true true (Int.negSucc 53) (Int.negSucc 26) q535 rfl q2680 :);
                                 have q2729 := (Oom.weaken true true (Int.negSucc 53) (Int.negSucc 26) q537 rfl q2681 :); have q2737 := (fun (q2685 : Oom.Holds true q2670) =>
                                 have q2690 := (Oom.fuse_pos _ _ _ _ _ _ q2688 rfl rfl rfl false _ q2689 q2685 :); have q2695 := (Oom.fuse_pos _ _ _ _ _ _ q2693 rfl rfl rfl false _ q2694 q2685 :);
                                 have q2700 := (Oom.fuse_pos _ _ _ _ _ _ q2698 rfl rfl rfl true _ q2699 q2685 :); have q2705 := (Oom.fuse_pos _ _ _ _ _ _ q2703 rfl rfl rfl true _ q2704 q2685 :);
                                 have q2710 := (Oom.fuse_pos _ _ _ _ _ _ q2708 rfl rfl rfl true _ q2709 q2685 :); have q2715 := (Oom.fuse_pos _ _ _ _ _ _ q2713 rfl rfl rfl true _ q2714 q2685 :);
                                 have q2720 := (Oom.fuse_pos _ _ _ _ _ _ q2718 rfl rfl rfl true _ q2719 q2685 :); have q2725 := (Oom.fuse_pos _ _ _ _ _ _ q2723 rfl rfl rfl true _ q2724 q2685 :);
                                 have q2730 := (Oom.fuse_pos _ _ _ _ _ _ q2728 rfl rfl rfl true _ q2729 q2685 :); have q2735 := (Oom.fuse_pos _ _ _ _ _ _ q2734 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2685 :);
                                 (q2671 q2672 q2690 q2695 q2700 q2705 q2710 q2715 q2720 q2725 q2730 q2735 :) :); (Oom.pivot _ _ q2684 q2737 :)
                               have q2756 := Oom.fuse_left _ _ _ _ _ _ q1514 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2757 := Oom.fuse_cancel _ _ _ _ _ _ q2756 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2758 := Oom.fuse_both _ _ _ _ _ _ q2757 Oom.dotU (Int.ofNat 1) (Int.negSucc 31) (Int.negSucc 30) rfl
                               have q2760 := Oom.fuse_left _ _ _ _ _ _ q1520 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2761 := Oom.fuse_cancel _ _ _ _ _ _ q2760 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2762 := Oom.fuse_both _ _ _ _ _ _ q2761 Oom.dotU (Int.ofNat 12) (Int.negSucc 31) (Int.negSucc 19) rfl
                               have q2764 := Oom.fuse_left _ _ _ _ _ _ q164 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2765 := Oom.fuse_cancel _ _ _ _ _ _ q2764 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2766 := Oom.fuse_both _ _ _ _ _ _ q2765 Oom.dotU (Int.ofNat 5) (Int.negSucc 31) (Int.negSucc 26) rfl
                               have q2768 := Oom.fuse_left _ _ _ _ _ _ q1529 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2769 := Oom.fuse_cancel _ _ _ _ _ _ q2768 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2770 := Oom.fuse_both _ _ _ _ _ _ q2769 Oom.dotU (Int.ofNat 1) (Int.negSucc 31) (Int.negSucc 30) rfl
                               have q2772 := Oom.fuse_left _ _ _ _ _ _ q1534 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2773 := Oom.fuse_cancel _ _ _ _ _ _ q2772 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2774 := Oom.fuse_both _ _ _ _ _ _ q2773 Oom.dotU (Int.ofNat 19) (Int.negSucc 31) (Int.negSucc 12) rfl
                               have q2776 := Oom.fuse_left _ _ _ _ _ _ q1539 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2777 := Oom.fuse_cancel _ _ _ _ _ _ q2776 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2778 := Oom.fuse_both _ _ _ _ _ _ q2777 Oom.dotU (Int.ofNat 19) (Int.negSucc 31) (Int.negSucc 12) rfl
                               have q2780 := Oom.fuse_left _ _ _ _ _ _ q1544 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2781 := Oom.fuse_cancel _ _ _ _ _ _ q2780 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2782 := Oom.fuse_both _ _ _ _ _ _ q2781 Oom.dotU (Int.ofNat 5) (Int.negSucc 31) (Int.negSucc 26) rfl
                               have q2784 := Oom.fuse_left _ _ _ _ _ _ q50 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2785 := Oom.fuse_cancel _ _ _ _ _ _ q2784 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2786 := Oom.fuse_both _ _ _ _ _ _ q2785 Oom.dotU (Int.ofNat 5) (Int.negSucc 31) (Int.negSucc 26) rfl
                               have q2788 := Oom.fuse_left _ _ _ _ _ _ q49 (Oom.L k) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2789 := Oom.fuse_left _ _ _ _ _ _ q2788 q594 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2790 := Oom.fuse_cancel _ _ _ _ _ _ q2789 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2791 := Oom.fuse_both _ _ _ _ _ _ q2790 Oom.dotU (Int.ofNat 5) (Int.negSucc 31) (Int.negSucc 26) rfl
                               have q2795 := fun (q2739 : Oom.Miss false (Oom.dot (Int.negSucc 31) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) Oom.dotZ)) → False)
                                 (q2740 : Oom.Miss false q257 → Oom.Miss false q520 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ)) → Oom.Miss false q522 → Oom.Miss true (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q521)) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q523)) → Oom.Miss true
                                 (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q525)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q527)) → Oom.Miss true
                                 (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q529)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                 (2 ^ shield 32)) q532)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q535)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                 (2 ^ shield 32)) q537)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q2669)) → False) (q2741 : Oom.Miss false q257) (q2742 : Oom.Miss false q520)
                                 (q2743 : Oom.Miss false q522) (q2744 : Oom.Miss true q524) (q2745 : Oom.Miss true q526) (q2746 : Oom.Miss true q528) (q2747 : Oom.Miss true q530) (q2748 : Oom.Miss true q533) (q2749 : Oom.Miss true q536)
                                 (q2750 : Oom.Miss true q538) (q2751 : Oom.Miss true q2670) => have q2753 := (fun (q2752 : Oom.Miss false (Oom.dot (Int.negSucc 31) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) Oom.dotZ))) =>
                                 q2739 q2752 :); have q2755 := (Oom.weaken true false (Int.negSucc 30) (Int.negSucc 0) q521 rfl q2743 :); have q2794 := (fun (q2754 : Oom.Holds false (Oom.dot (Int.negSucc 31) Oom.dotU (Oom.dot (Int.ofNat 1)
                                 (Oom.L (2 ^ shield 32)) Oom.dotZ))) => have q2759 := (Oom.fuse_pos _ _ _ _ _ _ q2758 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2755 q2754 :);
                                 have q2763 := (Oom.fuse_pos _ _ _ _ _ _ q2762 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2744 q2754 :); have q2767 := (Oom.fuse_pos _ _ _ _ _ _ q2766 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2745 q2754 :); have q2771 := (Oom.fuse_pos _ _ _ _ _ _ q2770 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2746 q2754 :);
                                 have q2775 := (Oom.fuse_pos _ _ _ _ _ _ q2774 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2747 q2754 :); have q2779 := (Oom.fuse_pos _ _ _ _ _ _ q2778 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2748 q2754 :); have q2783 := (Oom.fuse_pos _ _ _ _ _ _ q2782 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2749 q2754 :);
                                 have q2787 := (Oom.fuse_pos _ _ _ _ _ _ q2786 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2750 q2754 :);
                                 have q2792 := (Oom.fuse_pos _ _ _ _ _ _ q2791 rfl rfl rfl true _ q2751 q2754 :); (q2740 q2741 q2742 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q30 _ _ _ (@Eq.refl ℤ
                                 (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 26))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true
                                 (Int.negSucc 0) rfl) q2754) q2743 q2759 q2763 q2767 q2771 q2775 q2779 q2783 q2787 q2792 :) :); (Oom.pivot _ _ q2753 q2794 :)
                               let q2797 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1562 q519)
                               have q2815 := Oom.fuse_left _ _ _ _ _ _ q2691 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2816 := Oom.fuse_cancel _ _ _ _ _ _ q2815 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2817 := Oom.fuse_both _ _ _ _ _ _ q2816 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q2819 := Oom.fuse_left _ _ _ _ _ _ q2696 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2820 := Oom.fuse_cancel _ _ _ _ _ _ q2819 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2821 := Oom.fuse_both _ _ _ _ _ _ q2820 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
                               have q2823 := Oom.fuse_left _ _ _ _ _ _ q2701 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2824 := Oom.fuse_cancel _ _ _ _ _ _ q2823 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2825 := Oom.fuse_both _ _ _ _ _ _ q2824 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q2827 := Oom.fuse_left _ _ _ _ _ _ q2706 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2828 := Oom.fuse_cancel _ _ _ _ _ _ q2827 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2829 := Oom.fuse_both _ _ _ _ _ _ q2828 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q2831 := Oom.fuse_left _ _ _ _ _ _ q2711 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2832 := Oom.fuse_cancel _ _ _ _ _ _ q2831 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2833 := Oom.fuse_both _ _ _ _ _ _ q2832 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
                               have q2835 := Oom.fuse_left _ _ _ _ _ _ q2716 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2836 := Oom.fuse_cancel _ _ _ _ _ _ q2835 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2837 := Oom.fuse_both _ _ _ _ _ _ q2836 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
                               have q2839 := Oom.fuse_left _ _ _ _ _ _ q2721 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2840 := Oom.fuse_cancel _ _ _ _ _ _ q2839 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2841 := Oom.fuse_both _ _ _ _ _ _ q2840 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q2843 := Oom.fuse_left _ _ _ _ _ _ q2726 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2844 := Oom.fuse_cancel _ _ _ _ _ _ q2843 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2845 := Oom.fuse_both _ _ _ _ _ _ q2844 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q2847 := Oom.fuse_cancel _ _ _ _ _ _ q49 (Oom.L k) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q2848 := Oom.fuse_left _ _ _ _ _ _ q2847 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2849 := Oom.fuse_cancel _ _ _ _ _ _ q2848 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2850 := Oom.fuse_both _ _ _ _ _ _ q2849 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q2852 := Oom.fuse_left _ _ _ _ _ _ q2686 q594 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2853 := Oom.fuse_left _ _ _ _ _ _ q2852 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2854 := Oom.fuse_cancel _ _ _ _ _ _ q2853 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2855 := Oom.fuse_both _ _ _ _ _ _ q2854 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q2857 := Oom.fuse_cancel _ _ _ _ _ _ q2686 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2858 := Oom.fuse_both _ _ _ _ _ _ q2857 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q2861 := Oom.fuse_cancel _ _ _ _ _ _ q2691 q1562 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2862 := Oom.fuse_both _ _ _ _ _ _ q2861 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q2866 := fun (q2796 : Oom.Miss false q2797 → False) (q2798 : Oom.Miss false q257 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 Oom.dotZ)) → Oom.Miss false (Oom.dot
                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 q256)) → Oom.Miss true (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 q1565)) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 q1566)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1562 q1567)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 q1568)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1562 q1569)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 q1570)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1562 q1571)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) (Oom.dot (Int.ofNat 1)
                                 (Oom.L 1) Oom.dotZ)))) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 q1572)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1562 q1573)) → False)
                                 (q2799 : Oom.Miss false q257) (q2800 : Oom.Miss false q520) (q2801 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ))) (q2802 : Oom.Miss false q522)
                                 (q2803 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q521))) (q2804 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                 (2 ^ shield 32)) q523))) (q2805 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q525))) (q2806 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q527))) (q2807 : Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q529))) (q2808 : Oom.Miss true (Oom.dot
                                 (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q532))) (q2809 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q535)))
                                 (q2810 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q537))) (q2811 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                 (2 ^ shield 32)) q2669))) => have q2813 := (fun (q2812 : Oom.Miss false q2797) => q2796 q2812 :); have q2860 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 5) (Oom.dot (Int.negSucc 0) (Oom.L
                                 (2 ^ shield 32)) Oom.dotZ) rfl q2801 :); have q2865 := (fun (q2814 : Oom.Holds false q2797) => have q2818 := (Oom.fuse_pos _ _ _ _ _ _ q2817 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) true _ q2803 q2814 :); have q2822 := (Oom.fuse_pos _ _ _ _ _ _ q2821 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2804 q2814 :);
                                 have q2826 := (Oom.fuse_pos _ _ _ _ _ _ q2825 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2805 q2814 :); have q2830 := (Oom.fuse_pos _ _ _ _ _ _ q2829 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2806 q2814 :); have q2834 := (Oom.fuse_pos _ _ _ _ _ _ q2833 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2807 q2814 :);
                                 have q2838 := (Oom.fuse_pos _ _ _ _ _ _ q2837 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2808 q2814 :); have q2842 := (Oom.fuse_pos _ _ _ _ _ _ q2841 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2809 q2814 :); have q2846 := (Oom.fuse_pos _ _ _ _ _ _ q2845 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2810 q2814 :);
                                 have q2851 := (Oom.fuse_pos _ _ _ _ _ _ q2850 rfl rfl rfl true _ q2801 q2814 :); have q2856 := (Oom.fuse_pos _ _ _ _ _ _ q2855 rfl rfl rfl true _ q2811 q2814 :); have q2859 := (Oom.fuse_pos _ _ _ _ _ _ q2858
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2800 q2814 :); have q2863 := (Oom.fuse_pos _ _ _ _ _ _ q2862 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) false _ q2802 q2814 :); (q2798 q2799 q2859 q2860 q2863 q2818 q2822 q2826 q2830 q2834 q2838 q2842 q2846 q2851 q2856 :) :); (Oom.pivot _ _ q2813 q2865 :)
                               let q2870 := Oom.dot (Int.ofNat 1) (Oom.L k) q432
                               let q2871 := Oom.dot (Int.negSucc 26) Oom.dotU q2870
                               have q2886 := Oom.fuse_right _ _ _ _ _ _ q49 q426 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2887 := Oom.fuse_cancel _ _ _ _ _ _ q2886 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2888 := Oom.fuse_both _ _ _ _ _ _ q2887 Oom.dotU (Int.negSucc 0) (Int.negSucc 26) (Int.negSucc 27) rfl
                               have q2891 := Oom.fuse_right _ _ _ _ _ _ q1514 q426 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2892 := Oom.fuse_cancel _ _ _ _ _ _ q2891 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2893 := Oom.fuse_both _ _ _ _ _ _ q2892 Oom.dotU (Int.negSucc 0) (Int.negSucc 26) (Int.negSucc 27) rfl
                               have q2896 := Oom.fuse_right _ _ _ _ _ _ q1520 q426 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2897 := Oom.fuse_cancel _ _ _ _ _ _ q2896 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2898 := Oom.fuse_both _ _ _ _ _ _ q2897 Oom.dotU (Int.negSucc 19) (Int.negSucc 26) (Int.negSucc 46) rfl
                               have q2901 := Oom.fuse_right _ _ _ _ _ _ q164 q426 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2902 := Oom.fuse_cancel _ _ _ _ _ _ q2901 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2903 := Oom.fuse_both _ _ _ _ _ _ q2902 Oom.dotU (Int.negSucc 26) (Int.negSucc 26) (Int.negSucc 53) rfl
                               have q2906 := Oom.fuse_right _ _ _ _ _ _ q1529 q426 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2907 := Oom.fuse_cancel _ _ _ _ _ _ q2906 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2908 := Oom.fuse_both _ _ _ _ _ _ q2907 Oom.dotU (Int.negSucc 30) (Int.negSucc 26) (Int.negSucc 57) rfl
                               have q2911 := Oom.fuse_right _ _ _ _ _ _ q1534 q426 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2912 := Oom.fuse_cancel _ _ _ _ _ _ q2911 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2913 := Oom.fuse_both _ _ _ _ _ _ q2912 Oom.dotU (Int.negSucc 12) (Int.negSucc 26) (Int.negSucc 39) rfl
                               have q2916 := Oom.fuse_cancel _ _ _ _ _ _ q1529 q426 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q2917 := Oom.fuse_cancel _ _ _ _ _ _ q2916 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2918 := Oom.fuse_both _ _ _ _ _ _ q2917 Oom.dotU (Int.negSucc 12) (Int.negSucc 26) (Int.negSucc 39) rfl
                               have q2921 := Oom.fuse_cancel _ _ _ _ _ _ q2731 q426 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q2922 := Oom.fuse_cancel _ _ _ _ _ _ q2921 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2923 := Oom.fuse_both _ _ _ _ _ _ q2922 Oom.dotU (Int.negSucc 26) (Int.negSucc 26) (Int.negSucc 0) rfl
                               have q2925 := Oom.fuse_right _ _ _ _ _ _ q50 q426 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q2926 := Oom.fuse_cancel _ _ _ _ _ _ q2925 (Oom.L k) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2927 := Oom.fuse_both _ _ _ _ _ _ q2926 Oom.dotU (Int.negSucc 26) (Int.negSucc 26) (Int.negSucc 53) rfl
                               have q2932 := fun (q2869 : Oom.Miss false q257 → Oom.Miss false q433 → Oom.Miss false q435 → Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q441 → Oom.Miss true q444 → Oom.Miss true q445 → Oom.Miss true q447 → Oom.Miss true q2871 → False)
                                 (q2872 : Oom.Miss false q257 → Oom.Miss false q520 → Oom.Miss false q522 → Oom.Miss true q524 → Oom.Miss true q526 → Oom.Miss true q528 → Oom.Miss true q530 → Oom.Miss true q533 → Oom.Miss true q536 → Oom.Miss true q538 → False)
                                 (q2873 : Oom.Miss false q257) (q2874 : Oom.Miss false q433) (q2875 : Oom.Miss false q435) (q2876 : Oom.Miss true q437) (q2877 : Oom.Miss true q439) (q2878 : Oom.Miss true q441) (q2879 : Oom.Miss true q444)
                                 (q2880 : Oom.Miss true q445) (q2881 : Oom.Miss true q447) => have q2884 := (fun (q2882 : Oom.Miss true q2871) => q2869 q2873 q2874 q2875 q2876 q2877 q2878 q2879 q2880 q2881 q2882 :);
                                 have q2889 := (Oom.weaken true false (Int.negSucc 27) (Int.negSucc 0) q432 rfl q2874 :); have q2894 := (Oom.weaken true false (Int.negSucc 27) (Int.negSucc 0) q434 rfl q2875 :);
                                 have q2899 := (Oom.weaken true true (Int.negSucc 46) (Int.negSucc 19) q436 rfl q2876 :); have q2904 := (Oom.weaken true true (Int.negSucc 53) (Int.negSucc 26) q438 rfl q2877 :);
                                 have q2909 := (Oom.weaken true true (Int.negSucc 57) (Int.negSucc 30) q440 rfl q2878 :); have q2914 := (Oom.weaken true true (Int.negSucc 39) (Int.negSucc 12) q443 rfl q2879 :);
                                 have q2919 := (Oom.weaken true true (Int.negSucc 39) (Int.negSucc 12) q334 rfl q2880 :); have q2928 := (Oom.weaken true true (Int.negSucc 53) (Int.negSucc 26) q446 rfl q2881 :); have q2931 := (fun
                                 (q2885 : Oom.Holds true q2871) => have q2890 := (Oom.fuse_pos _ _ _ _ _ _ q2888 rfl rfl rfl false _ q2889 q2885 :); have q2895 := (Oom.fuse_pos _ _ _ _ _ _ q2893 rfl rfl rfl false _ q2894 q2885 :);
                                 have q2900 := (Oom.fuse_pos _ _ _ _ _ _ q2898 rfl rfl rfl true _ q2899 q2885 :); have q2905 := (Oom.fuse_pos _ _ _ _ _ _ q2903 rfl rfl rfl true _ q2904 q2885 :);
                                 have q2910 := (Oom.fuse_pos _ _ _ _ _ _ q2908 rfl rfl rfl true _ q2909 q2885 :); have q2915 := (Oom.fuse_pos _ _ _ _ _ _ q2913 rfl rfl rfl true _ q2914 q2885 :);
                                 have q2920 := (Oom.fuse_pos _ _ _ _ _ _ q2918 rfl rfl rfl true _ q2919 q2885 :); have q2924 := (Oom.fuse_pos _ _ _ _ _ _ q2923 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2885 :);
                                 have q2929 := (Oom.fuse_pos _ _ _ _ _ _ q2927 rfl rfl rfl true _ q2928 q2885 :); (q2872 q2873 q2890 q2895 q2900 q2905 q2910 q2915 q2920 q2924 q2929 :) :); (Oom.pivot _ _ q2884 q2931 :)
                               let q2934 := Oom.dot (Int.ofNat 1) q594 q432
                               let q2935 := Oom.dot (Int.negSucc 26) Oom.dotU q2934
                               have q2951 := Oom.fuse_left _ _ _ _ _ _ q2886 (Oom.L k) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q2952 := Oom.fuse_cancel _ _ _ _ _ _ q2951 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2953 := Oom.fuse_both _ _ _ _ _ _ q2952 Oom.dotU (Int.negSucc 26) (Int.negSucc 26) (Int.negSucc 53) rfl
                               have q2956 := Oom.fuse_cancel _ _ _ _ _ _ q2886 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2957 := Oom.fuse_both _ _ _ _ _ _ q2956 Oom.dotU (Int.negSucc 0) (Int.negSucc 26) (Int.negSucc 27) rfl
                               have q2960 := Oom.fuse_cancel _ _ _ _ _ _ q2891 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2961 := Oom.fuse_both _ _ _ _ _ _ q2960 Oom.dotU (Int.negSucc 0) (Int.negSucc 26) (Int.negSucc 27) rfl
                               have q2964 := Oom.fuse_cancel _ _ _ _ _ _ q2896 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2965 := Oom.fuse_both _ _ _ _ _ _ q2964 Oom.dotU (Int.negSucc 19) (Int.negSucc 26) (Int.negSucc 46) rfl
                               have q2968 := Oom.fuse_cancel _ _ _ _ _ _ q2901 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2969 := Oom.fuse_both _ _ _ _ _ _ q2968 Oom.dotU (Int.negSucc 26) (Int.negSucc 26) (Int.negSucc 53) rfl
                               have q2972 := Oom.fuse_cancel _ _ _ _ _ _ q2906 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2973 := Oom.fuse_both _ _ _ _ _ _ q2972 Oom.dotU (Int.negSucc 30) (Int.negSucc 26) (Int.negSucc 57) rfl
                               have q2976 := Oom.fuse_cancel _ _ _ _ _ _ q2911 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2977 := Oom.fuse_both _ _ _ _ _ _ q2976 Oom.dotU (Int.negSucc 12) (Int.negSucc 26) (Int.negSucc 39) rfl
                               have q2980 := Oom.fuse_cancel _ _ _ _ _ _ q2916 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2981 := Oom.fuse_both _ _ _ _ _ _ q2980 Oom.dotU (Int.negSucc 12) (Int.negSucc 26) (Int.negSucc 39) rfl
                               have q2984 := Oom.fuse_cancel _ _ _ _ _ _ q2921 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2985 := Oom.fuse_both _ _ _ _ _ _ q2984 Oom.dotU (Int.negSucc 26) (Int.negSucc 26) (Int.negSucc 0) rfl
                               have q2987 := Oom.fuse_cancel _ _ _ _ _ _ q2925 q594 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q2988 := Oom.fuse_both _ _ _ _ _ _ q2987 Oom.dotU (Int.negSucc 26) (Int.negSucc 26) (Int.negSucc 53) rfl
                               have q2993 := fun (q2933 : Oom.Miss false q257 → Oom.Miss false q433 → Oom.Miss false q435 → Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q441 → Oom.Miss true q444 → Oom.Miss true q445 → Oom.Miss true q447 → Oom.Miss true q2871 → Oom.Miss true q2935 → False)
                                 (q2936 : Oom.Miss false q257 → Oom.Miss false q597 → Oom.Miss false q599 → Oom.Miss true (Oom.dot (Int.negSucc 19) Oom.dotU q600) → Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU q601) → Oom.Miss true
                                 (Oom.dot (Int.negSucc 30) Oom.dotU q602) → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q603) → Oom.Miss true (Oom.dot (Int.negSucc 12) Oom.dotU q604) → Oom.Miss true (Oom.dot
                                 (Int.negSucc 26) Oom.dotU q605) → Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU q606) → Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU q608) → False) (q2937 : Oom.Miss false q257)
                                 (q2938 : Oom.Miss false q433) (q2939 : Oom.Miss false q435) (q2940 : Oom.Miss true q437) (q2941 : Oom.Miss true q439) (q2942 : Oom.Miss true q441) (q2943 : Oom.Miss true q444) (q2944 : Oom.Miss true q445)
                                 (q2945 : Oom.Miss true q447) (q2946 : Oom.Miss true q2871) => have q2949 := (fun (q2947 : Oom.Miss true q2935) => q2933 q2937 q2938 q2939 q2940 q2941 q2942 q2943 q2944 q2945 q2946 q2947 :);
                                 have q2954 := (Oom.weaken true true (Int.negSucc 53) (Int.negSucc 26) q2870 rfl q2946 :); have q2958 := (Oom.weaken true false (Int.negSucc 27) (Int.negSucc 0) q432 rfl q2938 :);
                                 have q2962 := (Oom.weaken true false (Int.negSucc 27) (Int.negSucc 0) q434 rfl q2939 :); have q2966 := (Oom.weaken true true (Int.negSucc 46) (Int.negSucc 19) q436 rfl q2940 :);
                                 have q2970 := (Oom.weaken true true (Int.negSucc 53) (Int.negSucc 26) q438 rfl q2941 :); have q2974 := (Oom.weaken true true (Int.negSucc 57) (Int.negSucc 30) q440 rfl q2942 :);
                                 have q2978 := (Oom.weaken true true (Int.negSucc 39) (Int.negSucc 12) q443 rfl q2943 :); have q2982 := (Oom.weaken true true (Int.negSucc 39) (Int.negSucc 12) q334 rfl q2944 :);
                                 have q2989 := (Oom.weaken true true (Int.negSucc 53) (Int.negSucc 26) q446 rfl q2945 :); have q2992 := (fun (q2950 : Oom.Holds true q2935) =>
                                 have q2955 := (Oom.fuse_pos _ _ _ _ _ _ q2953 rfl rfl rfl true _ q2954 q2950 :); have q2959 := (Oom.fuse_pos _ _ _ _ _ _ q2957 rfl rfl rfl false _ q2958 q2950 :);
                                 have q2963 := (Oom.fuse_pos _ _ _ _ _ _ q2961 rfl rfl rfl false _ q2962 q2950 :); have q2967 := (Oom.fuse_pos _ _ _ _ _ _ q2965 rfl rfl rfl true _ q2966 q2950 :);
                                 have q2971 := (Oom.fuse_pos _ _ _ _ _ _ q2969 rfl rfl rfl true _ q2970 q2950 :); have q2975 := (Oom.fuse_pos _ _ _ _ _ _ q2973 rfl rfl rfl true _ q2974 q2950 :);
                                 have q2979 := (Oom.fuse_pos _ _ _ _ _ _ q2977 rfl rfl rfl true _ q2978 q2950 :); have q2983 := (Oom.fuse_pos _ _ _ _ _ _ q2981 rfl rfl rfl true _ q2982 q2950 :);
                                 have q2986 := (Oom.fuse_pos _ _ _ _ _ _ q2985 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2950 :); have q2990 := (Oom.fuse_pos _ _ _ _ _ _ q2988 rfl rfl rfl true _ q2989 q2950 :);
                                 (q2936 q2937 q2959 q2963 q2967 q2971 q2975 q2979 q2983 q2986 q2990 q2955 :) :); (Oom.pivot _ _ q2949 q2992 :)
                               have q3011 := Oom.fuse_left _ _ _ _ _ _ q1514 q426 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q3012 := Oom.fuse_cancel _ _ _ _ _ _ q3011 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3013 := Oom.fuse_both _ _ _ _ _ _ q3012 Oom.dotU (Int.ofNat 1) (Int.negSucc 31) (Int.negSucc 30) rfl
                               have q3015 := Oom.fuse_left _ _ _ _ _ _ q1520 q426 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q3016 := Oom.fuse_cancel _ _ _ _ _ _ q3015 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3017 := Oom.fuse_both _ _ _ _ _ _ q3016 Oom.dotU (Int.ofNat 12) (Int.negSucc 31) (Int.negSucc 19) rfl
                               have q3019 := Oom.fuse_left _ _ _ _ _ _ q164 q426 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q3020 := Oom.fuse_cancel _ _ _ _ _ _ q3019 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3021 := Oom.fuse_both _ _ _ _ _ _ q3020 Oom.dotU (Int.ofNat 5) (Int.negSucc 31) (Int.negSucc 26) rfl
                               have q3023 := Oom.fuse_left _ _ _ _ _ _ q1529 q426 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q3024 := Oom.fuse_cancel _ _ _ _ _ _ q3023 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3025 := Oom.fuse_both _ _ _ _ _ _ q3024 Oom.dotU (Int.ofNat 1) (Int.negSucc 31) (Int.negSucc 30) rfl
                               have q3027 := Oom.fuse_left _ _ _ _ _ _ q1534 q426 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q3028 := Oom.fuse_cancel _ _ _ _ _ _ q3027 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3029 := Oom.fuse_both _ _ _ _ _ _ q3028 Oom.dotU (Int.ofNat 19) (Int.negSucc 31) (Int.negSucc 12) rfl
                               have q3031 := Oom.fuse_left _ _ _ _ _ _ q50 q426 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q3032 := Oom.fuse_cancel _ _ _ _ _ _ q3031 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3033 := Oom.fuse_both _ _ _ _ _ _ q3032 Oom.dotU (Int.ofNat 5) (Int.negSucc 31) (Int.negSucc 26) rfl
                               have q3035 := Oom.fuse_left _ _ _ _ _ _ q49 q426 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q3036 := Oom.fuse_left _ _ _ _ _ _ q3035 (Oom.L k) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q3037 := Oom.fuse_cancel _ _ _ _ _ _ q3036 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3038 := Oom.fuse_both _ _ _ _ _ _ q3037 Oom.dotU (Int.ofNat 5) (Int.negSucc 31) (Int.negSucc 26) rfl
                               have q3040 := Oom.fuse_left _ _ _ _ _ _ q3035 q594 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q3041 := Oom.fuse_cancel _ _ _ _ _ _ q3040 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3042 := Oom.fuse_both _ _ _ _ _ _ q3041 Oom.dotU (Int.ofNat 5) (Int.negSucc 31) (Int.negSucc 26) rfl
                               have q3046 := fun (q2994 : Oom.Miss false (Oom.dot (Int.negSucc 31) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) Oom.dotZ)) → False)
                                 (q2995 : Oom.Miss false q257 → Oom.Miss false q433 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ)) → Oom.Miss false q435 → Oom.Miss true (Oom.dot
                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q434)) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q436)) → Oom.Miss true
                                 (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q438)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q440)) → Oom.Miss true
                                 (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q443)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU q1568) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q446)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q2870)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU
                                 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q2934)) → False) (q2996 : Oom.Miss false q257) (q2997 : Oom.Miss false q433) (q2998 : Oom.Miss false q435) (q2999 : Oom.Miss true q437)
                                 (q3000 : Oom.Miss true q439) (q3001 : Oom.Miss true q441) (q3002 : Oom.Miss true q444) (q3003 : Oom.Miss true q445) (q3004 : Oom.Miss true q447) (q3005 : Oom.Miss true q2871) (q3006 : Oom.Miss true q2935) =>
                                 have q3008 := (fun (q3007 : Oom.Miss false (Oom.dot (Int.negSucc 31) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) Oom.dotZ))) => q2994 q3007 :); have q3010 := (Oom.weaken true false
                                 (Int.negSucc 30) (Int.negSucc 0) q434 rfl q2998 :); have q3045 := (fun (q3009 : Oom.Holds false (Oom.dot (Int.negSucc 31) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) Oom.dotZ))) =>
                                 have q3014 := (Oom.fuse_pos _ _ _ _ _ _ q3013 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3010 q3009 :); have q3018 := (Oom.fuse_pos _ _ _ _ _ _ q3017 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2999 q3009 :); have q3022 := (Oom.fuse_pos _ _ _ _ _ _ q3021 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3000 q3009 :);
                                 have q3026 := (Oom.fuse_pos _ _ _ _ _ _ q3025 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3001 q3009 :); have q3030 := (Oom.fuse_pos _ _ _ _ _ _ q3029 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3002 q3009 :); have q3034 := (Oom.fuse_pos _ _ _ _ _ _ q3033 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3004 q3009 :);
                                 have q3039 := (Oom.fuse_pos _ _ _ _ _ _ q3038 rfl rfl rfl true _ q3005 q3009 :); have q3043 := (Oom.fuse_pos _ _ _ _ _ _ q3042 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) true _ q3006 q3009 :); (q2995 q2996 q2997 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q30 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                                 (Int.negSucc 26))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q3009) q2998 q3014 q3018 q3022 q3026 q3030 (@Oom.fuse_pos _ _ _ _ _ q445
                                 (@Oom.fuse_both _ _ _ q1568 _ q334 (@Oom.fuse_cancel _ _ _ q334 _ q334 q1529 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) _ _ q3003 q3009) q3034 q3039 q3043 :) :); (Oom.pivot _ _ q3008 q3045 :)
                               let q3048 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1653 q432)
                               have q3066 := Oom.fuse_left _ _ _ _ _ _ q2891 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q3067 := Oom.fuse_cancel _ _ _ _ _ _ q3066 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3068 := Oom.fuse_both _ _ _ _ _ _ q3067 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q3070 := Oom.fuse_left _ _ _ _ _ _ q2896 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q3071 := Oom.fuse_cancel _ _ _ _ _ _ q3070 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3072 := Oom.fuse_both _ _ _ _ _ _ q3071 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
                               have q3074 := Oom.fuse_left _ _ _ _ _ _ q2901 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q3075 := Oom.fuse_cancel _ _ _ _ _ _ q3074 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3076 := Oom.fuse_both _ _ _ _ _ _ q3075 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q3078 := Oom.fuse_left _ _ _ _ _ _ q2906 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q3079 := Oom.fuse_cancel _ _ _ _ _ _ q3078 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3080 := Oom.fuse_both _ _ _ _ _ _ q3079 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q3082 := Oom.fuse_left _ _ _ _ _ _ q2911 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q3083 := Oom.fuse_cancel _ _ _ _ _ _ q3082 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3084 := Oom.fuse_both _ _ _ _ _ _ q3083 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
                               have q3086 := Oom.fuse_left _ _ _ _ _ _ q2916 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q3087 := Oom.fuse_cancel _ _ _ _ _ _ q3086 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3088 := Oom.fuse_both _ _ _ _ _ _ q3087 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) rfl
                               have q3090 := Oom.fuse_cancel _ _ _ _ _ _ q49 q426 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q3091 := Oom.fuse_left _ _ _ _ _ _ q3090 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q3092 := Oom.fuse_cancel _ _ _ _ _ _ q3091 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3093 := Oom.fuse_both _ _ _ _ _ _ q3092 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q3095 := Oom.fuse_left _ _ _ _ _ _ q2925 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q3096 := Oom.fuse_cancel _ _ _ _ _ _ q3095 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3097 := Oom.fuse_both _ _ _ _ _ _ q3096 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q3099 := Oom.fuse_left _ _ _ _ _ _ q2951 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q3100 := Oom.fuse_cancel _ _ _ _ _ _ q3099 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3101 := Oom.fuse_both _ _ _ _ _ _ q3100 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q3103 := Oom.fuse_left _ _ _ _ _ _ q2886 q594 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q3104 := Oom.fuse_left _ _ _ _ _ _ q3103 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q3105 := Oom.fuse_cancel _ _ _ _ _ _ q3104 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3106 := Oom.fuse_both _ _ _ _ _ _ q3105 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                               have q3108 := Oom.fuse_cancel _ _ _ _ _ _ q2886 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3109 := Oom.fuse_both _ _ _ _ _ _ q3108 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q3112 := Oom.fuse_cancel _ _ _ _ _ _ q2891 q1653 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3113 := Oom.fuse_both _ _ _ _ _ _ q3112 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                               have q3117 := fun (q3047 : Oom.Miss false q3048 → False) (q3049 : Oom.Miss false q257 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1656) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q256)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1653 q1565)) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q1566)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1653 q1567)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q1568)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1653 q1569)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q1570)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q1653 q1571)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) (Oom.dot (Int.ofNat 1)
                                 (Oom.L 1) Oom.dotZ)))) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q1572)) → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1653 q1573)) → False)
                                 (q3050 : Oom.Miss false q257) (q3051 : Oom.Miss false q433) (q3052 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ))) (q3053 : Oom.Miss false q435)
                                 (q3054 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q434))) (q3055 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                 (2 ^ shield 32)) q436))) (q3056 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q438))) (q3057 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q440))) (q3058 : Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q443))) (q3059 : Oom.Miss true (Oom.dot
                                 (Int.ofNat 19) Oom.dotU q1568)) (q3060 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q446))) (q3061 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q2870))) (q3062 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) q2934))) => have q3064 := (fun
                                 (q3063 : Oom.Miss false q3048) => q3047 q3063 :); have q3111 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 5) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ) rfl q3052 :);
                                 have q3116 := (fun (q3065 : Oom.Holds false q3048) => have q3069 := (Oom.fuse_pos _ _ _ _ _ _ q3068 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3054 q3065 :);
                                 have q3073 := (Oom.fuse_pos _ _ _ _ _ _ q3072 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3055 q3065 :); have q3077 := (Oom.fuse_pos _ _ _ _ _ _ q3076 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3056 q3065 :); have q3081 := (Oom.fuse_pos _ _ _ _ _ _ q3080 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3057 q3065 :);
                                 have q3085 := (Oom.fuse_pos _ _ _ _ _ _ q3084 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3058 q3065 :); have q3089 := (Oom.fuse_pos _ _ _ _ _ _ q3088 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3059 q3065 :); have q3094 := (Oom.fuse_pos _ _ _ _ _ _ q3093 rfl rfl rfl true _ q3052 q3065 :); have q3098 := (Oom.fuse_pos _ _ _ _ _ _ q3097
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3060 q3065 :); have q3102 := (Oom.fuse_pos _ _ _ _ _ _ q3101 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) true _ q3061 q3065 :); have q3107 := (Oom.fuse_pos _ _ _ _ _ _ q3106 rfl rfl rfl true _ q3062 q3065 :); have q3110 := (Oom.fuse_pos _ _ _ _ _ _ q3109 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3051 q3065 :); have q3114 := (Oom.fuse_pos _ _ _ _ _ _ q3113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3053 q3065 :);
                                 (q3049 q3050 q3110 q3111 q3114 q3069 q3073 q3077 q3081 q3085 q3089 q3094 q3098 q3102 q3107 :) :); (Oom.pivot _ _ q3064 q3116 :)
                               have q3118 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                               let q3125 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q143 (Oom.dot (Int.negSucc 0) q90 Oom.dotZ))
                               have q3137 := Oom.fuse_right _ _ _ _ _ _ q102 q90 (Int.negSucc 0) (Int.negSucc 2) rfl
                               have q3138 := Oom.fuse_cancel _ _ _ _ _ _ q3137 q143 (Int.negSucc 2) (Int.ofNat 1) rfl
                               have q3139 := Oom.fuse_both _ _ _ _ _ _ q3138 Oom.dotU (Int.negSucc 91) (Int.ofNat 0) (Int.negSucc 91) (@Eq.refl ℤ (Int.negSucc 91))
                               have q3141 := Oom.fuse_cancel _ _ _ _ _ _ q30 q90 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q3142 := Oom.fuse_cancel _ _ _ _ _ _ q3141 q143 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3143 := Oom.fuse_both _ _ _ _ _ _ q3142 Oom.dotU (Int.negSucc 26) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 26))
                               have q3145 := Oom.fuse_right _ _ _ _ _ _ q108 q90 (Int.negSucc 0) (Int.negSucc 2) rfl
                               have q3146 := Oom.fuse_cancel _ _ _ _ _ _ q3145 q143 (Int.negSucc 2) (Int.ofNat 1) rfl
                               have q3147 := Oom.fuse_both _ _ _ _ _ _ q3146 Oom.dotU (Int.negSucc 94) (Int.ofNat 0) (Int.negSucc 94) (@Eq.refl ℤ (Int.negSucc 94))
                               have q3149 := Oom.fuse_right _ _ _ _ _ _ q115 q90 (Int.negSucc 0) (Int.negSucc 2) rfl
                               have q3150 := Oom.fuse_cancel _ _ _ _ _ _ q3149 q143 (Int.negSucc 2) (Int.ofNat 1) rfl
                               have q3151 := Oom.fuse_both _ _ _ _ _ _ q3150 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) (@Eq.refl ℤ (Int.negSucc 76))
                               have q3153 := Oom.fuse_right _ _ _ _ _ _ q122 q90 (Int.negSucc 0) (Int.negSucc 1) rfl
                               have q3154 := Oom.fuse_cancel _ _ _ _ _ _ q3153 q143 (Int.negSucc 1) (Int.ofNat 1) rfl
                               have q3155 := Oom.fuse_both _ _ _ _ _ _ q3154 Oom.dotU (Int.negSucc 49) (Int.ofNat 0) (Int.negSucc 49) (@Eq.refl ℤ (Int.negSucc 49))
                               have q3157 := Oom.fuse_right _ _ _ _ _ _ q50 q90 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q3158 := Oom.fuse_cancel _ _ _ _ _ _ q3157 q143 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3159 := Oom.fuse_both _ _ _ _ _ _ q3158 Oom.dotU (Int.negSucc 26) (Int.ofNat 0) (Int.negSucc 26) (@Eq.refl ℤ (Int.negSucc 26))
                               have q3161 := Oom.fuse_right _ _ _ _ _ _ q128 q90 (Int.negSucc 0) (Int.negSucc 1) rfl
                               have q3162 := Oom.fuse_cancel _ _ _ _ _ _ q3161 q143 (Int.negSucc 1) (Int.ofNat 1) rfl
                               have q3163 := Oom.fuse_both _ _ _ _ _ _ q3162 Oom.dotU (Int.negSucc 64) (Int.ofNat 0) (Int.negSucc 64) (@Eq.refl ℤ (Int.negSucc 64))
                               have q3165 := Oom.fuse_right _ _ _ _ _ _ q49 q90 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q3166 := Oom.fuse_cancel _ _ _ _ _ _ q3165 q143 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3167 := Oom.fuse_both _ _ _ _ _ _ q3166 Oom.dotU (Int.negSucc 27) (Int.ofNat 0) (Int.negSucc 27) (@Eq.refl ℤ (Int.negSucc 27))
                               have q3171 := fun (q3124 : Oom.Miss false q3125 → False) (q3126 : Oom.Miss true q148 → Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q143 q91)) → Oom.Miss true q150 → Oom.Miss true q152 → Oom.Miss true q153 → Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot (Int.negSucc 0) q143 (Oom.dot (Int.ofNat 1)
                                 (Oom.L 1) Oom.dotZ))) → Oom.Miss false q155 → Oom.Miss true (Oom.dot (Int.negSucc 27) Oom.dotU q156) → False) (q3127 : Oom.Miss true (Oom.dot (Int.negSucc 91) Oom.dotU (Oom.dot (Int.negSucc 2) q90 q62)))
                                 (q3128 : Oom.Miss true (Oom.dot (Int.negSucc 94) Oom.dotU (Oom.dot (Int.negSucc 2) q90 q64))) (q3129 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU (Oom.dot (Int.negSucc 2) q90 q66)))
                                 (q3130 : Oom.Miss true (Oom.dot (Int.negSucc 49) Oom.dotU (Oom.dot (Int.negSucc 1) q90 q64))) (q3131 : Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot (Int.negSucc 0) q90 (Oom.dot (Int.ofNat 1)
                                 (Oom.L 1) Oom.dotZ)))) (q3132 : Oom.Miss false (Oom.dot (Int.negSucc 64) Oom.dotU (Oom.dot (Int.negSucc 1) q90 q62))) (q3133 : Oom.Miss true (Oom.dot (Int.negSucc 27) Oom.dotU (Oom.dot
                                 (Int.negSucc 0) q90 Oom.dotZ))) => have q3135 := (fun (q3134 : Oom.Miss false q3125) => q3124 q3134 :); have q3170 := (fun (q3136 : Oom.Holds false q3125) => have q3140 := (Oom.fuse_pos _ _ _ _ _ _ q3139
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3127 q3136 :); have q3144 := (Oom.fuse_pos _ _ _ _ _ _ q3143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _
                                 (Oom.miss_neg true (Int.negSucc 0) rfl) q3136 :); have q3148 := (Oom.fuse_pos _ _ _ _ _ _ q3147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3128 q3136 :);
                                 have q3152 := (Oom.fuse_pos _ _ _ _ _ _ q3151 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3129 q3136 :); have q3156 := (Oom.fuse_pos _ _ _ _ _ _ q3155 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3130 q3136 :); have q3160 := (Oom.fuse_pos _ _ _ _ _ _ q3159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3131 q3136 :);
                                 have q3164 := (Oom.fuse_pos _ _ _ _ _ _ q3163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3132 q3136 :); have q3168 := (Oom.fuse_pos _ _ _ _ _ _ q3167 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3133 q3136 :); (q3126 q3140 q3144 q3148 q3152 q3156 q3160 q3164 q3168 :) :); (Oom.pivot _ _ q3135 q3170 :)
                               have q3172 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q17))
                               let q3175 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q59 Oom.dotZ)
                               have q3185 := Oom.fuse_cancel _ _ _ _ _ _ q346 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3186 := Oom.fuse_both _ _ _ _ _ _ q3185 Oom.dotU (Int.negSucc 49) (Int.ofNat 0) (Int.negSucc 49) rfl
                               have q3188 := Oom.fuse_cancel _ _ _ _ _ _ q496 q59 (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q3189 := Oom.fuse_both _ _ _ _ _ _ q3188 Oom.dotU (Int.negSucc 76) (Int.ofNat 0) (Int.negSucc 76) rfl
                               have q3192 := fun (q3174 : Oom.Miss false q3175 → False) (q3176 : Oom.Miss false q63 → Oom.Miss true q65 → Oom.Miss true q67 → Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot (Int.ofNat 1)
                                 (Oom.L 1) Oom.dotZ)) → Oom.Miss true q40 → False) (q3177 : Oom.Miss true q40) (q3178 : Oom.Miss true (Oom.dot (Int.negSucc 76) Oom.dotU q41)) (q3179 : Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU
                                 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q3181 := (fun (q3180 : Oom.Miss false q3175) => q3174 q3180 :); have q3184 := (Oom.weaken true true (Int.negSucc 49) (Int.negSucc 26) q39 rfl q3177 :);
                                 have q3191 := (fun (q3182 : Oom.Holds false q3175) => have q3183 := (Oom.fuse_pos _ _ _ _ _ _ q305 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q3182 :);
                                 have q3187 := (Oom.fuse_pos _ _ _ _ _ _ q3186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3184 q3182 :); have q3190 := (Oom.fuse_pos _ _ _ _ _ _ q3189 (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3178 q3182 :); (q3176 q3183 q3187 q3190 q3179 q3177 :) :); (Oom.pivot _ _ q3181 q3191 :)
                               have q3205 := fun (q3193 : Oom.Miss false q63 → Oom.Miss true q92 → Oom.Miss true q65 → Oom.Miss true q67 → Oom.Miss true (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False)
                                 (q3194 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q90 q39)) → False) (q3195 : Oom.Miss false q63) (q3196 : Oom.Miss true q65) (q3197 : Oom.Miss true q67) (q3198 : Oom.Miss true
                                 (Oom.dot (Int.negSucc 26) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q3199 : Oom.Miss true q40) => have q3201 := (fun (q3200 : Oom.Miss true q92) => q3193 q3195 q3200 q3196 q3197 q3198 :);
                                 have q3204 := (fun (q3202 : Oom.Holds true q92) => q3194 (@Oom.fuse_pos _ _ _ _ q92 q40 (@Oom.fuse_both _ _ _ _ q91 q39 (@Oom.fuse_cancel _ _ _ q39 _ q39 q346 q90 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                                 (@Eq.refl ℤ (Int.negSucc 26))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3199 q3202) :); (Oom.pivot _ _ q3201 q3204 :)
                               have q3208 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                               have q3209 := fun (q1 : Nat.lt q4 q24) => have q1349 := (fun (q1344 : Oom.Miss true q1347) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
                                 (@Oom.Order.step _ _ q1345 q1326 _ q1346 rfl) q1344) :); have q1457 := (Oom.combine _ _ _ q1343 (Oom.FM.Forward.lift1 _ _ q1349 q1455) q1456 :); have q1459 := (Oom.combine _ _ _ q1304
                                 (@Oom.Laws.L_leRow q22 _ (@Oom.eq_le q22 _ rfl)) (Oom.combine _ _ _ q1324 q1457 q1458) :); have q1465 := (Oom.combine _ _ _ q1270 (Oom.combine _ _ _ q1288 q1459 q1463) q1464 :);
                                 have q1468 := (Oom.combine _ _ _ q1230 (Oom.combine _ _ _ q1250 q1465 q1466) q1467 :); have q1469 := (Oom.combine _ _ _ q1138 q1161 (Oom.combine _ _ _ q1183 q1209 q1468) :);
                                 have q1475 := (Oom.combine _ _ _ q1097 (Oom.combine _ _ _ q1117 q1469 q1473) q1474 :); have q1477 := (Oom.combine _ _ _ q1051 q1052 (Oom.combine _ _ _ q1073 q1475 q1476) :);
                                 have q1479 := (Oom.combine _ _ _ q1004 (Oom.combine _ _ _ q1028 q1477 q1478) (And.left (@Oom.Laws.L_mulRow_up _ n q11 rfl)) :); have q1485 := (Oom.combine _ _ _ q960
                                 (Oom.combine _ _ _ q983 q1479 q1483) q1484 :); have q1486 := (Oom.combine _ _ _ q885 q898 (Oom.combine _ _ _ q926 q927 q1485) :); have q1492 := (Oom.combine _ _ _ q834
                                 (Oom.combine _ _ _ q860 q1486 q1490) q1491 :); have q1494 := (Oom.combine _ _ _ q779 q780 (Oom.combine _ _ _ q806 q1492 q1493) :); have q1497 := (Oom.combine _ _ _ q738 (Oom.combine _ _ _ q757 q1494
                                 (And.left q1495)) q1496 :); have q2650 := (Oom.combine _ _ _ q2632 (Oom.combine _ _ _ q2649 q1349 q1456) q1458 :); have q2651 := (Oom.combine _ _ _ q2613 (@Oom.Laws.L_leRow q22 _
                                 (@Oom.eq_le q22 _ rfl)) q2650 :); have q2652 := (Oom.combine _ _ _ q2582 (Oom.combine _ _ _ q2599 q2651 q1463) q1464 :); have q2653 := (Oom.combine _ _ _ q2545 (Oom.combine _ _ _ q2564 q2652 q1466) q1467 :);
                                 have q2654 := (Oom.combine _ _ _ q2504 q1161 (Oom.combine _ _ _ q2525 q1209 q2653) :); have q2655 := (Oom.combine _ _ _ q2467 (Oom.combine _ _ _ q2486 q2654 q1473) q1474 :);
                                 have q2656 := (Oom.combine _ _ _ q2425 q1052 (Oom.combine _ _ _ q2445 q2655 q1476) :); have q2657 := (Oom.combine _ _ _ q2381 (Oom.combine _ _ _ q2404 q2656 q1478) (And.left
                                 (@Oom.Laws.L_mulRow_up _ n q11 rfl)) :); have q2658 := (Oom.combine _ _ _ q2337 (Oom.combine _ _ _ q2360 q2657 q1483) q1484 :); have q2659 := (Oom.combine _ _ _ q2283 q898
                                 (Oom.combine _ _ _ q2308 q927 q2658) :); have q2660 := (Oom.combine _ _ _ q2233 (Oom.combine _ _ _ q2260 q2659 q1490) q1491 :); have q2661 := (Oom.combine _ _ _ q2180 q780
                                 (Oom.combine _ _ _ q2205 q2660 q1493) :); have q2662 := (Oom.combine _ _ _ q2130 (Oom.combine _ _ _ q2158 q2661 (And.left q1495)) q1496 :); have q2663 := (Oom.combine _ _ _ q2076 q1362
                                 (Oom.combine _ _ _ q2100 q710 q2662) :); have q2664 := (Oom.combine _ _ _ q1911 q1399 (Oom.combine _ _ _ q1993 q1390 q2663) :); have q2665 := (Oom.combine _ _ _ q1735 q1736
                                 (Oom.combine _ _ _ q1807 q1808 q2664) :); have q2666 := (Oom.combine _ _ _ q1560 q1380 (Oom.combine _ _ _ q1650 (And.right q1651) q2665) :); have q2667 := (Oom.combine _ _ _ q666
                                 (Oom.combine _ _ _ q692 q710 q1497) q2666 :); have q2867 := (Oom.combine _ _ _ q2795 q1380 (Oom.combine _ _ _ q2866 (And.left q1651) q2665) :); have q2868 := (Oom.combine _ _ _ q591 q2667
                                 (Oom.combine _ _ _ q2738 q2867 q2666) :); have q3119 := (Oom.combine _ _ _ q3117 q3118 (Oom.combine _ _ _ q1807 q1808 q2664) :); have q3120 := (Oom.combine _ _ _ q2993
                                 (Oom.combine _ _ _ q3046 q1380 q3119) q2666 :); have q3121 := (Oom.combine _ _ _ q2932 q3120 (Oom.combine _ _ _ q2738 q2867 q2666) :); have q3122 := (Oom.combine _ _ _ q360
                                 (Oom.FM.Forward.lift3 _ _ _ _ q365 q411 q416 q424) (Oom.combine _ _ _ q514 q2868 q3121) :); have q3123 := (Oom.combine _ _ _ q251 (Oom.FM.Forward.lift2 _ _ _ q259 q325 q330) q3122 :);
                                 have q3173 := (Oom.combine _ _ _ q141 (Oom.combine _ _ _ q194 q201 q3123) (Oom.combine _ _ _ q3171 q3172 q3123) :); have q3206 := (Oom.combine _ _ _ q3205 (Oom.combine _ _ _ q194 q201 q3123)
                                 (Oom.Laws.L_leRow _ _ (Oom.C.self n)) :); have q3207 := (Oom.combine _ _ _ q57 (Oom.combine _ _ _ q87 q88 q3173) (Oom.combine _ _ _ q3192 q302 q3206) :); (Oom.combine _ _ _ q35 q3207 q3208 :)
                               exact Nat.le_of_not_gt q3209)

section Serial
variable [Bus α] [Finite (Pin α)]

/-- Pin serialization into a Fin key. Supplies sortable keys generically
without a custom comparator. -/
def serial (a : α) : Fin (2 ^ width α) :=
  let u : Bits (width α) := send a ∘ (Finite.equivFin (Pin α)).symm
  ⟨ofBits u, ofBits_lt u⟩

theorem serial_injective : Function.Injective (serial (α := α)) := by
  intro a b e
  have h := congrArg (fun v => bits (width α) v.val) e
  simp only [serial, bits_ofBits] at h
  exact Bus.inj ((Finite.equivFin _).symm.surjective.injective_comp_right h)

theorem Gates.serial_wire : Gates (serial (α := α)) 0 := by
  unfold serial Function.comp
  (suffices q0 : (tally fun (i : Fin (width α)) => OfNat.ofNat (nat_lit 0)) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) ≤ OfNat.ofNat (nat_lit 0) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q1 := @Finite.of_fintype (Fin (width α)) (Fin.fintype (width α))
      have q3 := @Cost.send_wire _ _ _ _ _ (fun s => s) (@Cost.own α qi1)
      have q5 := fun (q2 : Fin (width α)) => Cost.eval q3 (DFunLike.coe (Equiv.symm (Finite.equivFin (Pin α))) q2)
      have q8 := fun (q6 : α) => @ofBits_lt (width α) (send q6 ∘ DFunLike.coe (Equiv.symm (Finite.equivFin (Pin α))))
      have q9 := @Cost.last α (Bits (width α)) instBusForall (Deck.own α) (fun s x => send s (DFunLike.coe (Equiv.symm (Finite.equivFin (Pin α))) x))
      have q10 := @Cost.fin _ _ _ _ (fun (s : α) => ofBits ((fun (s : α) (x : Fin (width α)) => send s (DFunLike.coe (Equiv.symm (Finite.equivFin (Pin α))) x)) s)) q8 (Cost.map q9 (@fromBits (width α)))
      exact Cost.le (Cost.bind (@Cost.lam _ _ _ q1 _ _ _ _ q5) q10) q0)); 
        (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1 _
         have q2 := @Finite.of_fintype (Fin (width α)) (Fin.fintype (width α))
         let q3 := (tally fun (i : Fin (width α)) => OfNat.ofNat (nat_lit 0)) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))
         have q4 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q3))
         have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
         have q6 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
         let q7 := Oom.L q3
         have q8 := Oom.fuse_cancel _ _ _ _ _ _ q6 q7 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q9 := Oom.fuse_both _ _ _ _ _ _ q8 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
         have q10 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
         have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
         have q12 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q13 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
         have q14 := Oom.fuse_pos _ _ _ _ _ _ q13 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
         have q15 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
         have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q18 := Oom.fuse_neg _ _ _ _ _ _ q17 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q14
         have q19 := Oom.fuse_both _ _ _ _ _ _ q12 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q20 := Oom.fuse_pos _ _ _ _ _ _ q19 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
         have q21 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q20
         have q22 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q10) q18 q21
         have q23 := Oom.fuse_cancel _ _ _ _ _ _ q11 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
         have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
         have q25 := Oom.fuse_pos _ _ _ _ _ _ q24 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q22)
         have q26 := Oom.fuse_neg _ _ _ _ _ _ q9 rfl rfl rfl false false q25
         have q27 := @Eq.refl ℕ (@Finset.sum (Fin (width α)) ℕ _ (@Finset.univ (Fin (width α)) (Fintype.ofFinite (Fin (width α)))) (fun i => 0))
         have q28 := Oom.eq_le (tally fun (i : Fin (width α)) => OfNat.ofNat (nat_lit 0)) _ q27
         let q29 := Nat.card (Fin (width α)) * peak fun (i : Fin (width α)) => OfNat.ofNat (nat_lit 0)
         have q30 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q29))
         have q32 := peak_le (fun (q31 : Fin (width α)) => Nat.le_refl 0)
         let q33 := Oom.L (peak fun (i : Fin (width α)) => OfNat.ofNat (nat_lit 0))
         have q34 := Oom.fuse_cancel _ _ _ _ _ _ q15 q33 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
         have q36 := Oom.fuse_neg _ _ _ _ _ _ q35 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q14
         have q37 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q33 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _
           (Oom.Laws.L_leRow _ _ q32) q36
         have q38 := Oom.fuse_cancel _ _ _ _ _ _ q11 q33 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q40 := Oom.fuse_pos _ _ _ _ _ _ q39 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q37)
         let q41 := Oom.L q29
         let q42 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q41 Oom.dotZ)
         have q43 := Oom.FM.Forward.constImp (Oom.Miss false q42) _ q40
         have q44 := Oom.FM.Forward.lift2 (Oom.Miss false q42) _ _ (And.right q30) (@Oom.FM.Forward.trivialImp _) q43
         have q45 := Oom.fuse_cancel _ _ _ _ _ _ q11 q41 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
         have q47 := Oom.fuse_pos _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q44)
         have q48 := Oom.fuse_left _ _ _ _ _ _ q5 q41 (Int.ofNat 1) (Int.ofNat 1) rfl
         let q49 := @Oom.L (@Finset.sum (Fin (width α)) ℕ _ (@Finset.univ (Fin (width α)) (Fintype.ofFinite (Fin (width α)))) (fun i => 0))
         have q50 := Oom.fuse_cancel _ _ _ _ _ _ q48 q49 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q51 := Oom.fuse_both _ _ _ _ _ _ q50 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
         have q52 := Oom.fuse_neg _ _ _ _ _ _ q51 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q47
         have q53 := @Oom.sum_bound (Fin (width α)) (Fintype.ofFinite (Fin (width α))) (fun i => 0)
         have q54 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q49 (Oom.dot (Int.ofNat 1) q41 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q53) q52
         have q55 := Oom.fuse_cancel _ _ _ _ _ _ q11 q49 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
         have q57 := Oom.fuse_pos _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q54)
         have q58 := Oom.fuse_left _ _ _ _ _ _ q5 q49 (Int.ofNat 1) (Int.ofNat 1) rfl
         let q59 := Oom.L (tally fun (i : Fin (width α)) => OfNat.ofNat (nat_lit 0))
         have q60 := Oom.fuse_cancel _ _ _ _ _ _ q58 q59 (Int.negSucc 0) (Int.negSucc 0) rfl
         have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
         have q62 := Oom.fuse_neg _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q57
         have q63 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q59 (Oom.dot (Int.ofNat 1) q49 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q28) q62
         have q64 := Oom.fuse_cancel _ _ _ _ _ _ q11 q59 (Int.ofNat 1) (Int.negSucc 0) rfl
         have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
         have q66 := Oom.fuse_pos _ _ _ _ _ _ q65 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q63)
         have q67 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q7 Oom.dotZ))) _ q66
         have q69 := Oom.fuse_cancel _ _ _ _ _ _ q11 q7 (Int.negSucc 0) (Int.ofNat 1) rfl
         have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
         have q73 := fun (q1 : Nat.lt 0 q3) => have q68 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q71 := (Oom.fuse_pos _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true)
           (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q68 :); (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q7 (Oom.dot (Int.ofNat 1) (Oom.L
                                                                                            (0 + 0)) Oom.dotZ)))) _ _ (And.right q4) q26 q67 q71 :)
         exact Nat.le_of_not_gt q73)

end Serial

theorem Gates.append_fin [Bus α] {m : ℕ} :
    Gates (fun p : (Fin m → α) × (Fin n → α) => Fin.append p.1 p.2) 0 := by
  apply Makes.free
  rintro _ ⟨⟨i, b⟩, rfl⟩
  induction i using Fin.addCases with
  | left i =>
    refine .inl ⟨Sum.inl ⟨i, b⟩, ?_⟩
    change (fun p => send (p.1 i) b) =
      fun p : (Fin m → α) × (Fin n → α) => send (Fin.append p.1 p.2 _) b
    simp
  | right i =>
    refine .inl ⟨Sum.inr ⟨i, b⟩, ?_⟩
    change (fun p => send (p.2 i) b) =
      fun p : (Fin m → α) × (Fin n → α) => send (Fin.append p.1 p.2 _) b
    simp

/-- Memory records first, then query records; sort by address and the
forward-fill reaches each query since its data record comes first on ties. -/
theorem deliver_batch [LinearOrder α] {m : ℕ} (mem : Fin m → ι)
    (covers : Function.Surjective mem)
    (key : ι → α) (inj : Function.Injective key)
    (data : ι → β) (query : Fin n → ι) (i : Fin n) :
    deliver (Fin.append (fun j => key (mem j)) (fun j => key (query j)))
      (Fin.append (fun j => some (data (mem j))) (fun _ => none))
      (i.natAdd m) = some (data (query i)) := by
  obtain ⟨j, h⟩ := covers (query i)
  apply deliver_rule (j := j.castAdd n)
  · rw [Fin.le_def]; simp; omega
  · simp [h]
  · simp [h]
  · intro k
    induction k using Fin.addCases with
    | left l =>
      intro e
      have : mem l = query i := inj (by simpa using e)
      simp [this]
    | right l => simp

/-- Written explicitly this way to trigger the efficient circuit bound;
using plain application repeatedly could pay for each lookup. -/
def batch (data : ι → α) (addr : κ → ι) : κ → α := data ∘ addr

variable [Bus ι] [Finite (Pin ι)] [Finite ι] [Finite κ] [Bus α] [Finite (Pin α)]

set_option maxHeartbeats 4000000 in
theorem Gates.batch_wire :
    Gates (fun p : (ι → α) × (κ → ι) => batch p.1 p.2)
      (2 ^ (shield 80) * sortCost (Nat.card ι + Nat.card κ) (width ι + width α)) := by
  suffices Gates (fun p : (ι → α) × (κ → ι) => fun i => some (p.1 (p.2 i)))
      (2 ^ (shield 80) * sortCost (Nat.card ι + Nat.card κ) (width ι + width α)) by
    apply Makes.restrict this
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact ⟨⟨i, some j⟩, rfl⟩
  let a := (Finite.equivFin ι).symm
  let b := (Finite.equivFin κ).symm
  refine Gates.congr (f := fun p : (ι → α) × (κ → ι) =>
    let results := deliver
      (Fin.append (fun j => serial (a j)) (fun j => serial (p.2 (b j))))
      (Fin.append (fun j => some (p.1 (a j))) (fun _ => none))
    fun i => results ((b.symm i).natAdd _)) ?_ ?_
  · (suffices q0 : ((OfNat.ofNat (nat_lit 0) + tally fun (i : Fin (Nat.card κ)) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0) + ((tally fun (i : Fin (Nat.card ι)) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat
       (nat_lit 0)) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 2) ^ shield (OfNat.ofNat (nat_lit 32)) * sortCost (Nat.card ι + Nat.card κ) (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
       (nat_lit 128) * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) (OfNat.ofNat (nat_lit 2) ^ width ι)) + width (Fin (OfNat.ofNat (nat_lit 2) ^ width ι)) + width α) + tally fun (i : κ) => OfNat.ofNat
       (nat_lit 0)) ≤ OfNat.ofNat (nat_lit 2) ^ shield (OfNat.ofNat (nat_lit 80)) * sortCost (Nat.card ι + Nat.card κ) (width ι + width α) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 _ qi3 qi4 qi5
        have q1 := @Finite.of_fintype (Fin (Nat.card κ)) (Fin.fintype (Nat.card κ))
        have q3 := @Cost.snd _ _ _ _ _ _ _ (fun s => s) (@Cost.own ((ι → α) × (κ → ι)) instBusProd)
        have q5 := fun (q2 : Fin (Nat.card κ)) => Cost.map (Cost.eval q3 (DFunLike.coe b q2)) (@serial_wire _ _ qi2)
        let q6 := 2 ^ width ι
        have q7 := @Cost.const ((ι → α) × (κ → ι)) (Fin (Nat.card ι) → Fin q6) instBusForall (Deck.own ((ι → α) × (κ → ι))) (fun j => serial (DFunLike.coe a j))
        have q8 := @append_fin (Fin q6) (Nat.card κ) instBusFin (Nat.card ι)
        have q9 := Cost.map (Cost.pair q7 (@Cost.lam _ _ _ q1 _ _ _ _ q5)) q8
        have q10 := @Finite.of_fintype (Fin (Nat.card ι)) (Fin.fintype (Nat.card ι))
        have q12 := @Cost.fst _ _ _ _ _ _ _ (fun s => s) (@Cost.own ((ι → α) × (κ → ι)) instBusProd)
        have q14 := fun (q11 : Fin (Nat.card ι)) => Cost.map (Cost.eval q12 (DFunLike.coe a q11)) (@someOpt α qi4)
        have q15 := @Cost.const ((ι → α) × (κ → ι)) (Fin (Nat.card κ) → Option α) instBusForall (Deck.own ((ι → α) × (κ → ι))) (fun x => none)
        have q16 := @append_fin (Option α) (Nat.card κ) instBusOption (Nat.card ι)
        have q17 := Cost.map (Cost.pair (@Cost.lam _ _ _ q10 _ _ _ _ q14) q15) q16
        have q18 := @Cost.fst _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Fin q6 × Fin q6) instBusProd)
        have q19 := @Cost.snd _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Fin q6 × Fin q6) instBusProd)
        have q20 := @deliver_wire _ _ (Nat.card ι + Nat.card κ) _ _ (@instFinitePinFin q6) _ qi5 _ (Cost.map (Cost.pair q18 q19) (@fin_le q6))
        have q22 := @Cost.last ((ι → α) × (κ → ι)) (Fin (Nat.card ι + Nat.card κ) → Option α) instBusForall (Deck.own ((ι → α) × (κ → ι))) (fun s => deliver (Fin.append (fun j => serial (DFunLike.coe a j)) fun j => serial (s.2
          (DFunLike.coe b j))) (Fin.append (fun j => some (s.1 (DFunLike.coe a j))) fun x => none))
        have q24 := fun (q21 : κ) => Cost.eval q22 (Fin.natAdd (Nat.card ι) (DFunLike.coe (Equiv.symm b) q21))
        have q25 := Cost.bind (Cost.map (Cost.pair q9 q17) q20) (@Cost.lam _ _ _ qi3 _ _ _ _ q24)
        exact Cost.le q25 q0)); (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 _ _ qi2 qi3 _
                                 let q2 := Nat.card ι + Nat.card κ
                                 let q3 := width ι + width α
                                 let q4 := sortCost q2 q3
                                 let q5 := 2 ^ shield 80 * q4
                                 have q6 := @Finite.of_fintype (Fin (Nat.card κ)) (Fin.fintype (Nat.card κ))
                                 let q7 := tally fun (i : Fin (Nat.card κ)) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
                                 let q8 := 0 + q7
                                 let q9 := q8 + 0
                                 have q10 := @Finite.of_fintype (Fin (Nat.card ι)) (Fin.fintype (Nat.card ι))
                                 let q11 := (tally fun (i : Fin (Nat.card ι)) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0)
                                 let q12 := q11 + 0
                                 let q13 := q9 + q12
                                 let q14 := 2 ^ width ι
                                 let q15 := 1 + Nat.clog 2 q14
                                 let q16 := 128 * q15
                                 let q17 := 0 + 0 + q16
                                 let q18 := q17 + width (Fin q14)
                                 let q19 := q18 + width α
                                 let q20 := sortCost q2 q19
                                 let q21 := 2 ^ shield 32 * q20
                                 let q22 := q13 + q21
                                 let q23 := q22 + tally fun (i : κ) => OfNat.ofNat (nat_lit 0)
                                 have q29 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 37)
                                 have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.negSucc 36) (Int.negSucc 0) rfl
                                 have q34 := fun (q24 : Oom.Miss true (Oom.dot (Int.negSucc 36) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q25 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L 1) Oom.dotZ)) → False) => have q27 := (fun (q26 : Oom.Miss true (Oom.dot (Int.negSucc 36) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q24 q26 :); have q33 := (fun (q28 : Oom.Holds true
                                   (Oom.dot (Int.negSucc 36) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q32 := (Oom.fuse_pos _ _ _ _ _ _ q31 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q28 :);
                                   (q25 q32 :) :); (Oom.pivot _ _ q27 q33 :)
                                 let q36 := 1 + q2
                                 let q37 := Oom.L q36
                                 let q38 := Oom.dot (Int.ofNat 1) q37 Oom.dotZ
                                 let q39 := Oom.dot (Int.ofNat 0) Oom.dotU q38
                                 let q41 := Oom.dot (Int.negSucc 0) q37 Oom.dotZ
                                 have q45 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 65)
                                 have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.negSucc 64) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q51 := fun (q35 : Oom.Miss false q39 → False) (q40 : Oom.Miss false (Oom.dot (Int.negSucc 64) Oom.dotU q41) → Oom.Miss true (Oom.dot (Int.negSucc 36) Oom.dotU (Oom.dot (Int.ofNat 1)
                                   (Oom.L 1) Oom.dotZ)) → False) (q42 : Oom.Miss true (Oom.dot (Int.negSucc 36) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q49 := (fun (q44 : Oom.Holds false q39) =>
                                   have q48 := (Oom.fuse_pos _ _ _ _ _ _ q47 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q44 :); (q40 q48 q42 :) :); (Oom.pivot _ _ (fun (q43 : Oom.Miss false q39) => q35 q43) q49 :)
                                 have q52 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q36))
                                 have q53 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                 have q54 := Oom.fuse_left _ _ _ _ _ _ q53 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q57 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                 have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q60 := Oom.fuse_pos _ _ _ _ _ _ q59 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 rfl))
                                 have q61 := Oom.fuse_neg _ _ _ _ _ _ q56 rfl rfl rfl false false q60
                                 have q62 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q37 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q52 q61
                                 let q64 := 1 + Nat.clog 2 q2
                                 let q65 := Oom.L q64
                                 let q66 := Oom.dot (Int.ofNat 1) q65 Oom.dotZ
                                 let q67 := Oom.dot (Int.ofNat 0) Oom.dotU q66
                                 let q69 := Oom.dot (Int.negSucc 2) q65 q41
                                 let q70 := Oom.dot (Int.negSucc 101) Oom.dotU q69
                                 let q71 := Oom.dot (Int.negSucc 0) q65 Oom.dotZ
                                 let q72 := Oom.dot (Int.negSucc 1) q65 q41
                                 let q73 := Oom.dot (Int.negSucc 64) Oom.dotU q72
                                 have q78 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1)
                                 have q79 := Oom.fuse_left _ _ _ _ _ _ q78 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q80 := Oom.fuse_cancel _ _ _ _ _ _ q79 q65 (Int.negSucc 2) (Int.ofNat 1) rfl
                                 have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.negSucc 101) (Int.ofNat 0) (Int.negSucc 101) rfl
                                 have q84 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 38)
                                 have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q65 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.negSucc 37) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q88 := Oom.fuse_left _ _ _ _ _ _ q57 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q89 := Oom.fuse_cancel _ _ _ _ _ _ q88 q65 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q90 := Oom.fuse_both _ _ _ _ _ _ q89 Oom.dotU (Int.negSucc 36) (Int.ofNat 0) (Int.negSucc 36) rfl
                                 have q92 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
                                 have q93 := Oom.fuse_left _ _ _ _ _ _ q92 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q94 := Oom.fuse_cancel _ _ _ _ _ _ q93 q65 (Int.negSucc 1) (Int.ofNat 1) rfl
                                 have q95 := Oom.fuse_both _ _ _ _ _ _ q94 Oom.dotU (Int.negSucc 64) (Int.ofNat 0) (Int.negSucc 64) rfl
                                 have q99 := fun (q63 : Oom.Miss false q67 → False) (q68 : Oom.Miss true q70 → Oom.Miss true (Oom.dot (Int.negSucc 37) Oom.dotU q71) → Oom.Miss true (Oom.dot (Int.negSucc 36) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q65 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false q73 → False) (q74 : Oom.Miss false (Oom.dot (Int.negSucc 64) Oom.dotU q41)) (q75 : Oom.Miss true (Oom.dot
                                   (Int.negSucc 36) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q82 := (Oom.weaken true false (Int.negSucc 101) (Int.negSucc 64) q41 rfl q74 :); have q97 := (fun
                                   (q77 : Oom.Holds false q67) => have q83 := (Oom.fuse_pos _ _ _ _ _ _ q81 rfl rfl rfl true _ q82 q77 :); have q87 := (Oom.fuse_pos _ _ _ _ _ _ q86 rfl rfl rfl true _ (Oom.miss_neg true
                                   (Int.negSucc 0) rfl) q77 :); have q91 := (Oom.fuse_pos _ _ _ _ _ _ q90 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q75 q77 :);
                                   have q96 := (Oom.fuse_pos _ _ _ _ _ _ q95 rfl rfl rfl false _ q74 q77 :); (q68 q83 q87 q91 q96 :) :); (Oom.pivot _ _ (fun (q76 : Oom.Miss false q67) => q63 q76) q97 :)
                                 have q100 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q64))
                                 have q101 := Oom.fuse_cancel _ _ _ _ _ _ q54 q65 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q103 := Oom.fuse_neg _ _ _ _ _ _ q102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q60
                                 have q104 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q65 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q100 q103
                                 let q106 := 2 ^ shield 64 * q36
                                 let q107 := q64 ^ 2
                                 let q108 := q106 * q107
                                 let q109 := Oom.L q108
                                 let q110 := Oom.dot (Int.ofNat 64) Oom.dotU (Oom.dot (Int.negSucc 0) q109 (Oom.dot (Int.ofNat 2) q65 q38))
                                 let q112 := Oom.dot (Int.ofNat 1) q109 q72
                                 let q113 := Oom.dot (Int.negSucc 110) Oom.dotU q112
                                 let q114 := Oom.dot (Int.ofNat 1) q109 q69
                                 let q115 := Oom.dot (Int.negSucc 101) Oom.dotU q114
                                 let q116 := Oom.dot (Int.ofNat 1) q109 (Oom.dot (Int.negSucc 2) q65 (Oom.dot (Int.negSucc 0) q37 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))
                                 let q117 := Oom.dot (Int.negSucc 100) Oom.dotU q116
                                 have q124 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 47)
                                 have q125 := Oom.fuse_cancel _ _ _ _ _ _ q124 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q126 := Oom.fuse_cancel _ _ _ _ _ _ q125 q65 (Int.negSucc 1) (Int.ofNat 2) rfl
                                 have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 q109 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.negSucc 110) (Int.ofNat 64) (Int.negSucc 0) rfl
                                 have q130 := Oom.fuse_cancel _ _ _ _ _ _ q57 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q131 := Oom.fuse_both _ _ _ _ _ _ q130 q65 (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) rfl
                                 have q132 := Oom.fuse_cancel _ _ _ _ _ _ q131 q109 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q133 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.negSucc 101) (Int.ofNat 64) (Int.negSucc 37) (@Eq.refl ℤ (Int.negSucc 37))
                                 have q135 := Oom.fuse_cancel _ _ _ _ _ _ q88 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q136 := Oom.fuse_both _ _ _ _ _ _ q135 q65 (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) rfl
                                 have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 q109 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.negSucc 100) (Int.ofNat 64) (Int.negSucc 36) (@Eq.refl ℤ (Int.negSucc 36))
                                 have q142 := fun (q105 : Oom.Miss false q110 → False) (q111 : Oom.Miss true q70 → Oom.Miss true q113 → Oom.Miss true q115 → Oom.Miss true q117 → Oom.Miss false q73 → False) (q118 : Oom.Miss true q70)
                                   (q119 : Oom.Miss true (Oom.dot (Int.negSucc 37) Oom.dotU q71)) (q120 : Oom.Miss true (Oom.dot (Int.negSucc 36) Oom.dotU (Oom.dot (Int.negSucc 0) q65 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))
                                   (q121 : Oom.Miss false q73) => have q140 := (fun (q123 : Oom.Holds false q110) => have q129 := (Oom.fuse_pos _ _ _ _ _ _ q128 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q123 :);
                                   have q134 := (Oom.fuse_pos _ _ _ _ _ _ q133 rfl rfl rfl true _ q119 q123 :); have q139 := (Oom.fuse_pos _ _ _ _ _ _ q138 rfl rfl rfl true _ q120 q123 :); (q111 q118 q129 q134 q139 q121 :) :);
                                   (Oom.pivot _ _ (fun (q122 : Oom.Miss false q110) => q105 q122) q140 :)
                                 let q144 := Oom.L q107
                                 let q145 := Oom.L q106
                                 let q147 := Oom.dot (Int.negSucc 0) q109 Oom.dotZ
                                 let q148 := Oom.dot (Int.negSucc 0) Oom.dotU q147
                                 have q150 := fun (q143 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q109 (Oom.dot (Int.ofNat 1) q144 (Oom.dot (Int.ofNat 1) q145 Oom.dotZ))))) (q146 : Oom.Miss false q148) =>
                                   And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q108)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q109 _ _ _ (@Oom.Order.step _ _ q145 q144 _ _ rfl) rfl) q143) q146
                                 have q151 := Oom.fuse_right _ _ _ _ _ _ q53 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q152 := Oom.fuse_left _ _ _ _ _ _ q151 q145 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q153 := Oom.fuse_right _ _ _ _ _ _ q152 q65 (Int.ofNat 2) (Int.negSucc 1) rfl
                                 have q154 := Oom.fuse_left _ _ _ _ _ _ q153 q144 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 q109 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0) (Int.ofNat 64) (Int.negSucc 63) rfl
                                 have q157 := Oom.fuse_left _ _ _ _ _ _ q57 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q158 := Oom.fuse_left _ _ _ _ _ _ q157 q145 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 q65 (Int.negSucc 1) (Int.ofNat 2) rfl
                                 have q160 := Oom.fuse_cancel _ _ _ _ _ _ q159 q144 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q161 := Oom.fuse_both _ _ _ _ _ _ q160 Oom.dotU (Int.negSucc 63) (Int.ofNat 0) (Int.negSucc 63) rfl
                                 let q164 := Oom.dot (Int.negSucc 0) q145 Oom.dotZ
                                 let q165 := Oom.dot (Int.negSucc 0) Oom.dotU q164
                                 have q167 := fun (q162 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q145 (Oom.dot (Int.ofNat 1) q37 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 64)) Oom.dotZ)))))
                                   (q163 : Oom.Miss false q165) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q106)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q145 _ _ _ (@Oom.Order.step _ _ _ q37 _ _ rfl) rfl) q162) q163
                                 have q168 := Oom.fuse_left _ _ _ _ _ _ q53 (Oom.L (2 ^ shield 64)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q169 := Oom.fuse_cancel _ _ _ _ _ _ q168 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 q145 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 0) (Int.ofNat 64) (Int.negSucc 63) (@Eq.refl ℤ (Int.negSucc 63))
                                 have q172 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 64))
                                 have q173 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 64) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 64)) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (shield_eq 64)))
                                 have q174 := Oom.fuse_cancel _ _ _ _ _ _ q57 (Oom.V (shield 64)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.negSucc 63) (Int.ofNat 64) (Int.ofNat 0) rfl
                                 have q176 := Oom.fuse_pos _ _ _ _ _ _ q175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q173
                                 have q177 := Oom.fuse_left _ _ _ _ _ _ q53 (Oom.V (shield 64)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q178 := Oom.fuse_cancel _ _ _ _ _ _ q177 (Oom.L (2 ^ shield 64)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 0) (Int.ofNat 64) (Int.negSucc 63) (@Eq.refl ℤ (Int.negSucc 63))
                                 have q180 := Oom.fuse_neg _ _ _ _ _ _ q179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q176
                                 have q181 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 64)) (Oom.dot (Int.ofNat 1) (Oom.V (shield 64)) Oom.dotZ)))) _ q172 q180
                                 have q182 := Oom.fuse_cancel _ _ _ _ _ _ q57 (Oom.L (2 ^ shield 64)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.negSucc 63) (Int.ofNat 64) (Int.ofNat 0) rfl
                                 have q184 := Oom.fuse_pos _ _ _ _ _ _ q183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q181)
                                 have q185 := Oom.fuse_neg _ _ _ _ _ _ q171 rfl rfl rfl false false q184
                                 have q186 := Oom.FM.Forward.lift2 _ _ _ q167 q185 (@Oom.fuse_neg _ _ _ q165 _ _ (@Oom.fuse_both _ _ _ q164 _ q41 (@Oom.fuse_cancel _ _ _ _ q38 q41 q151 q145 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (@Oom.fuse_pos _ _ _ _ q39 _ q47 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true
                                   (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ q39 q62)))
                                 have q187 := Oom.fuse_cancel _ _ _ _ _ _ q130 q145 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.negSucc 63) (Int.ofNat 64) (Int.ofNat 0) rfl
                                 have q189 := Oom.fuse_pos _ _ _ _ _ _ q188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q186)
                                 have q190 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q107) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                                 have q191 := Oom.fuse_right _ _ _ _ _ _ q53 q65 (Int.ofNat 2) (Int.negSucc 1) rfl
                                 have q192 := Oom.fuse_cancel _ _ _ _ _ _ q191 q144 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q194 := Oom.fuse_cancel _ _ _ _ _ _ q92 q65 (Int.negSucc 1) (Int.ofNat 1) rfl
                                 have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q196 := Oom.fuse_pos _ _ _ _ _ _ q195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q104)
                                 have q197 := Oom.fuse_neg _ _ _ _ _ _ q193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q196
                                 let q198 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q144 Oom.dotZ)
                                 have q199 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q144 (Oom.dot (Int.ofNat 2) q65 Oom.dotZ)))) (Oom.Miss false q198) _ q190
                                   (@Oom.FM.Forward.trivialImp _) q197
                                 have q200 := Oom.fuse_pos _ _ _ _ _ _ q161 rfl rfl rfl true _ q189 (Oom.FM.Forward.toHolds _ _ q199)
                                 have q201 := Oom.fuse_neg _ _ _ _ _ _ q156 rfl rfl rfl false false q200
                                 have q202 := Oom.fuse_right _ _ _ _ _ _ q151 q65 (Int.ofNat 2) (Int.negSucc 1) rfl
                                 have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 q109 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.negSucc 0) (Int.ofNat 64) (Int.negSucc 64) (@Eq.refl ℤ (Int.negSucc 64))
                                 have q205 := Oom.fuse_pos _ _ _ _ _ _ q95 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ q39 _ q47 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl)
                                   (@Oom.FM.Forward.toHolds _ q39 q62)) (Oom.FM.Forward.toHolds _ _ q104)
                                 have q206 := Oom.fuse_neg _ _ _ _ _ _ q204 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q205
                                 let q208 := Oom.dot (Int.negSucc 63) Oom.dotU q112
                                 have q217 := Oom.fuse_right _ _ _ _ _ _ q57 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q218 := Oom.fuse_right _ _ _ _ _ _ q217 q65 (Int.negSucc 1) (Int.negSucc 1) rfl
                                 have q219 := Oom.fuse_cancel _ _ _ _ _ _ q218 q109 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.negSucc 0) (Int.negSucc 63) (Int.negSucc 64) rfl
                                 have q224 := fun (q207 : Oom.Miss false q208 → False) (q209 : Oom.Miss true q70 → Oom.Miss true q113 → Oom.Miss true q115 → Oom.Miss true q117 → Oom.Miss false q148 → False) (q210 : Oom.Miss true q70)
                                   (q211 : Oom.Miss true q113) (q212 : Oom.Miss true q115) (q213 : Oom.Miss true q117) (q214 : Oom.Miss false q73) => have q222 := (fun (q216 : Oom.Holds false q208) =>
                                   have q221 := (Oom.fuse_pos _ _ _ _ _ _ q220 rfl rfl rfl false _ q214 q216 :); (q209 q210 q211 q212 q213 q221 :) :); (Oom.pivot _ _ (fun (q215 : Oom.Miss false q208) => q207 q215) q222 :)
                                 have q229 := fun (q225 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q109 (Oom.dot (Int.negSucc 0) q144 q164)))) (q226 : Oom.Miss false q165) (q227 : Oom.Miss false q198) =>
                                   Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q109 _ _ _ (@Oom.Order.step _ _ q145 q144 _ q164 rfl) rfl) q225) q226 q227
                                 have q230 := Oom.fuse_right _ _ _ _ _ _ q53 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q231 := Oom.fuse_left _ _ _ _ _ _ q230 q145 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q232 := Oom.fuse_right _ _ _ _ _ _ q231 q65 (Int.negSucc 1) (Int.ofNat 2) rfl
                                 have q233 := Oom.fuse_left _ _ _ _ _ _ q232 q144 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q234 := Oom.fuse_cancel _ _ _ _ _ _ q233 q109 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 0) (Int.negSucc 63) (Int.ofNat 64) rfl
                                 have q236 := Oom.fuse_left _ _ _ _ _ _ q57 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q237 := Oom.fuse_left _ _ _ _ _ _ q236 q145 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q238 := Oom.fuse_cancel _ _ _ _ _ _ q237 q65 (Int.ofNat 2) (Int.negSucc 1) rfl
                                 have q239 := Oom.fuse_cancel _ _ _ _ _ _ q238 q144 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.ofNat 64) (Int.ofNat 0) (Int.ofNat 64) rfl
                                 have q245 := fun (q241 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q145 (Oom.dot (Int.negSucc 0) q37 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 64)) Oom.dotZ)))))
                                   (q242 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 64)) Oom.dotZ))) (q243 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q41)) =>
                                   Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q145 _ _ _ (@Oom.Order.step _ _ _ q37 _ _ rfl) rfl) q241) q242 q243
                                 have q246 := Oom.fuse_left _ _ _ _ _ _ q53 (Oom.L (2 ^ shield 64)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q248 := Oom.fuse_cancel _ _ _ _ _ _ q247 q145 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q249 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.ofNat 0) (Int.negSucc 63) (Int.ofNat 64) (@Eq.refl ℤ (Int.ofNat 64))
                                 have q250 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 64))
                                 have q251 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 63) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 64)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 64)))
                                 have q252 := Oom.fuse_cancel _ _ _ _ _ _ q57 (Oom.V (shield 64)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q253 := Oom.fuse_both _ _ _ _ _ _ q252 Oom.dotU (Int.ofNat 64) (Int.negSucc 63) (Int.ofNat 0) rfl
                                 have q254 := Oom.fuse_pos _ _ _ _ _ _ q253 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q251
                                 have q255 := Oom.fuse_left _ _ _ _ _ _ q53 (Oom.V (shield 64)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q256 := Oom.fuse_cancel _ _ _ _ _ _ q255 (Oom.L (2 ^ shield 64)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.ofNat 0) (Int.negSucc 63) (Int.ofNat 64) (@Eq.refl ℤ (Int.ofNat 64))
                                 have q258 := Oom.fuse_neg _ _ _ _ _ _ q257 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q254
                                 have q259 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 64)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 64)) Oom.dotZ)))) _ q250 q258
                                 have q260 := Oom.fuse_cancel _ _ _ _ _ _ q57 (Oom.L (2 ^ shield 64)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q261 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.ofNat 64) (Int.negSucc 63) (Int.ofNat 0) rfl
                                 have q262 := Oom.fuse_pos _ _ _ _ _ _ q261 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q259)
                                 have q263 := Oom.fuse_neg _ _ _ _ _ _ q249 rfl rfl rfl false false q262
                                 have q264 := Oom.fuse_cancel _ _ _ _ _ _ q45 (Oom.L (2 ^ shield 64)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.negSucc 0) (Int.negSucc 63) (Int.negSucc 0) rfl
                                 have q266 := Oom.fuse_pos _ _ _ _ _ _ q265 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q259)
                                 let q267 := Oom.dot (Int.negSucc 63) Oom.dotU (Oom.dot (Int.ofNat 1) q145 q41)
                                 have q268 := Oom.FM.Forward.constImp (Oom.Miss false q267) _ q266
                                 have q269 := Oom.FM.Forward.lift3 _ _ _ _ q245 q263 q268 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ q39 _ (@Oom.fuse_both _ _ _ q41 q38 _ q130 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0)))
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ q39 q62)))
                                 have q270 := Oom.fuse_cancel _ _ _ _ _ _ q57 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q271 := Oom.fuse_cancel _ _ _ _ _ _ q270 q145 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q272 := Oom.fuse_both _ _ _ _ _ _ q271 Oom.dotU (Int.ofNat 64) (Int.negSucc 63) (Int.ofNat 0) rfl
                                 have q273 := Oom.fuse_pos _ _ _ _ _ _ q272 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q269)
                                 have q274 := Oom.fuse_pos _ _ _ _ _ _ q240 rfl rfl rfl true _ q273 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_powRow_lo q64 _ q107 (@Eq.refl ℕ q107) 2 (@Eq.refl ℕ 2) (@Eq.refl Bool true)))
                                 have q275 := Oom.fuse_neg _ _ _ _ _ _ q235 rfl rfl rfl false false q274
                                 have q276 := Oom.fuse_cancel _ _ _ _ _ _ q217 q145 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q277 := Oom.fuse_both _ _ _ _ _ _ q276 Oom.dotU (Int.negSucc 0) (Int.negSucc 63) (Int.negSucc 64) rfl
                                 have q278 := Oom.fuse_pos _ _ _ _ _ _ q47 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q62)
                                 have q279 := Oom.fuse_pos _ _ _ _ _ _ q277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q278 (Oom.FM.Forward.toHolds _ _ q269)
                                 have q280 := Oom.FM.Forward.constImp (Oom.Miss false q208) _ q279
                                 have q281 := Oom.fuse_right _ _ _ _ _ _ q57 q65 (Int.negSucc 1) (Int.negSucc 1) rfl
                                 have q282 := Oom.fuse_cancel _ _ _ _ _ _ q281 q144 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q284 := Oom.fuse_pos _ _ _ _ _ _ q195 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q104)
                                 have q285 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q107) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                                 have q286 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q144 (Oom.dot (Int.negSucc 1) q65 Oom.dotZ))) q285
                                 have q287 := Oom.fuse_pos _ _ _ _ _ _ q283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q284 q286
                                 have q288 := Oom.FM.Forward.constImp (Oom.Miss false q208) _ q287
                                 let q290 := Oom.L (width ι)
                                 let q291 := Oom.dot (Int.ofNat 1) q290 q114
                                 let q292 := Oom.dot (Int.negSucc 100) Oom.dotU q291
                                 let q293 := Oom.dot (Int.negSucc 109) Oom.dotU q114
                                 let q295 := Oom.dot (Int.negSucc 0) q290 Oom.dotZ
                                 let q296 := Oom.dot (Int.negSucc 0) Oom.dotU q295
                                 let q297 := Oom.dot (Int.negSucc 0) q290 q147
                                 let q298 := Oom.dot (Int.negSucc 0) Oom.dotU q297
                                 let q299 := Oom.dot (Int.negSucc 0) q290 q66
                                 let q300 := Oom.dot (Int.negSucc 46) Oom.dotU q299
                                 let q301 := Oom.dot (Int.negSucc 0) q290 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                                 let q302 := Oom.dot (Int.negSucc 36) Oom.dotU q301
                                 have q313 := Oom.fuse_right _ _ _ _ _ _ q217 q65 (Int.negSucc 2) (Int.negSucc 2) rfl
                                 have q314 := Oom.fuse_right _ _ _ _ _ _ q313 q109 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q315 := Oom.fuse_cancel _ _ _ _ _ _ q314 q290 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q316 := Oom.fuse_both _ _ _ _ _ _ q315 Oom.dotU (Int.negSucc 0) (Int.negSucc 100) (Int.negSucc 101) rfl
                                 have q318 := Oom.fuse_cancel _ _ _ _ _ _ q313 q109 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q319 := Oom.fuse_cancel _ _ _ _ _ _ q318 q290 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.negSucc 0) (Int.negSucc 100) (Int.negSucc 101) rfl
                                 have q322 := Oom.fuse_both _ _ _ _ _ _ q217 q65 (Int.ofNat 1) (Int.negSucc 2) (Int.negSucc 1) rfl
                                 have q323 := Oom.fuse_right _ _ _ _ _ _ q322 q109 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q324 := Oom.fuse_cancel _ _ _ _ _ _ q323 q290 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q325 := Oom.fuse_both _ _ _ _ _ _ q324 Oom.dotU (Int.negSucc 46) (Int.negSucc 100) (Int.negSucc 147) rfl
                                 have q328 := Oom.fuse_right _ _ _ _ _ _ q88 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q329 := Oom.fuse_right _ _ _ _ _ _ q328 q65 (Int.negSucc 2) (Int.negSucc 2) rfl
                                 have q330 := Oom.fuse_right _ _ _ _ _ _ q329 q109 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q331 := Oom.fuse_cancel _ _ _ _ _ _ q330 q290 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q332 := Oom.fuse_both _ _ _ _ _ _ q331 Oom.dotU (Int.negSucc 36) (Int.negSucc 100) (Int.negSucc 137) rfl
                                 have q336 := fun (q289 : Oom.Miss true (Oom.dot (Int.negSucc 110) Oom.dotU q69) → Oom.Miss true q113 → Oom.Miss true q292 → Oom.Miss true q293 → Oom.Miss true q117 → Oom.Miss false q148 → False)
                                   (q294 : Oom.Miss false q148 → Oom.Miss false q296 → Oom.Miss false q298 → Oom.Miss true q300 → Oom.Miss true q302 → False) (q303 : Oom.Miss true q70) (q304 : Oom.Miss true q113) (q305 : Oom.Miss true q115)
                                   (q306 : Oom.Miss true q117) (q307 : Oom.Miss false q148) => have q309 := (Oom.weaken true true (Int.negSucc 110) (Int.negSucc 101) q69 rfl q303 :); have q310 := (Oom.weaken true true (Int.negSucc 109)
                                   (Int.negSucc 101) q114 rfl q305 :); have q311 := (fun (q308 : Oom.Miss true q292) => q289 q309 q304 q308 q310 q306 q307 :); have q326 := (Oom.weaken true true (Int.negSucc 147)
                                   (Int.negSucc 110) q112 rfl q304 :); have q333 := (Oom.weaken true true (Int.negSucc 137) (Int.negSucc 100) q116 rfl q306 :); have q335 := (fun (q312 : Oom.Holds true q292) =>
                                   have q317 := (Oom.fuse_pos _ _ _ _ _ _ q316 rfl rfl rfl false _ q305 q312 :); have q321 := (Oom.fuse_pos _ _ _ _ _ _ q320 rfl rfl rfl false _ q303 q312 :);
                                   have q327 := (Oom.fuse_pos _ _ _ _ _ _ q325 rfl rfl rfl true _ q326 q312 :); have q334 := (Oom.fuse_pos _ _ _ _ _ _ q332 rfl rfl rfl true _ q333 q312 :); (q294 q307 q317 q321 q327 q334 :) :);
                                   (Oom.pivot _ _ q311 q335 :)
                                 let q338 := Oom.L (width α)
                                 let q339 := Oom.dot (Int.ofNat 1) q338 q114
                                 let q340 := Oom.dot (Int.negSucc 109) Oom.dotU q339
                                 let q342 := Oom.dot (Int.negSucc 0) q338 Oom.dotZ
                                 let q343 := Oom.dot (Int.negSucc 0) Oom.dotU q342
                                 let q344 := Oom.dot (Int.negSucc 0) q338 q147
                                 let q345 := Oom.dot (Int.negSucc 0) Oom.dotU q344
                                 let q346 := Oom.dot (Int.negSucc 0) q338 q66
                                 let q347 := Oom.dot (Int.ofNat 1) q290 Oom.dotZ
                                 let q348 := Oom.dot (Int.negSucc 0) q338 q347
                                 let q349 := Oom.dot (Int.negSucc 0) q338 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                                 have q360 := Oom.fuse_left _ _ _ _ _ _ q314 q290 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q361 := Oom.fuse_cancel _ _ _ _ _ _ q360 q338 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q362 := Oom.fuse_both _ _ _ _ _ _ q361 Oom.dotU (Int.negSucc 36) (Int.negSucc 109) (Int.negSucc 146) rfl
                                 have q365 := Oom.fuse_cancel _ _ _ _ _ _ q314 q338 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q366 := Oom.fuse_both _ _ _ _ _ _ q365 Oom.dotU (Int.negSucc 0) (Int.negSucc 109) (Int.negSucc 110) rfl
                                 have q369 := Oom.fuse_cancel _ _ _ _ _ _ q318 q338 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q370 := Oom.fuse_both _ _ _ _ _ _ q369 Oom.dotU (Int.negSucc 0) (Int.negSucc 109) (Int.negSucc 110) rfl
                                 have q372 := Oom.fuse_cancel _ _ _ _ _ _ q323 q338 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q373 := Oom.fuse_both _ _ _ _ _ _ q372 Oom.dotU (Int.negSucc 46) (Int.negSucc 109) (Int.negSucc 156) rfl
                                 have q376 := Oom.fuse_cancel _ _ _ _ _ _ q330 q338 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q377 := Oom.fuse_both _ _ _ _ _ _ q376 Oom.dotU (Int.negSucc 36) (Int.negSucc 109) (Int.negSucc 146) rfl
                                 have q381 := fun (q337 : Oom.Miss true (Oom.dot (Int.negSucc 112) Oom.dotU q69) → Oom.Miss true q113 → Oom.Miss true q340 → Oom.Miss true q292 → Oom.Miss true q293 → Oom.Miss true q117 → False)
                                   (q341 : Oom.Miss false q148 → Oom.Miss false q343 → Oom.Miss false q345 → Oom.Miss true (Oom.dot (Int.negSucc 46) Oom.dotU q346) → Oom.Miss true (Oom.dot (Int.negSucc 36) Oom.dotU q348) → Oom.Miss true
                                   (Oom.dot (Int.negSucc 36) Oom.dotU q349) → False) (q350 : Oom.Miss true (Oom.dot (Int.negSucc 110) Oom.dotU q69)) (q351 : Oom.Miss true q113) (q352 : Oom.Miss true q292) (q353 : Oom.Miss true q293)
                                   (q354 : Oom.Miss true q117) (q355 : Oom.Miss false q148) => have q357 := (Oom.weaken true true (Int.negSucc 112) (Int.negSucc 110) q69 rfl q350 :); have q358 := (fun (q356 : Oom.Miss true q340) =>
                                   q337 q357 q351 q356 q352 q353 q354 :); have q363 := (Oom.weaken true true (Int.negSucc 146) (Int.negSucc 100) q291 rfl q352 :); have q367 := (Oom.weaken true true (Int.negSucc 110)
                                   (Int.negSucc 109) q114 rfl q353 :); have q374 := (Oom.weaken true true (Int.negSucc 156) (Int.negSucc 110) q112 rfl q351 :); have q378 := (Oom.weaken true true (Int.negSucc 146)
                                   (Int.negSucc 100) q116 rfl q354 :); have q380 := (fun (q359 : Oom.Holds true q340) => have q364 := (Oom.fuse_pos _ _ _ _ _ _ q362 rfl rfl rfl true _ q363 q359 :);
                                   have q368 := (Oom.fuse_pos _ _ _ _ _ _ q366 rfl rfl rfl false _ q367 q359 :); have q371 := (Oom.fuse_pos _ _ _ _ _ _ q370 rfl rfl rfl false _ q350 q359 :);
                                   have q375 := (Oom.fuse_pos _ _ _ _ _ _ q373 rfl rfl rfl true _ q374 q359 :); have q379 := (Oom.fuse_pos _ _ _ _ _ _ q377 rfl rfl rfl true _ q378 q359 :); (q341 q355 q368 q371 q375 q364 q379 :) :);
                                   (Oom.pivot _ _ q358 q380 :)
                                 let q384 := Oom.dot (Int.negSucc 144) Oom.dotU q69
                                 let q385 := Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) q69
                                 let q386 := Oom.dot (Int.negSucc 144) Oom.dotU q385
                                 let q387 := Oom.dot (Int.negSucc 142) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) q112)
                                 let q388 := Oom.dot (Int.negSucc 141) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) q339)
                                 let q389 := Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) q291
                                 let q390 := Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) q114
                                 let q391 := Oom.dot (Int.negSucc 141) Oom.dotU q390
                                 let q392 := Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) q116
                                 have q403 := Oom.fuse_left _ _ _ _ _ _ q157 q65 (Int.negSucc 2) (Int.negSucc 2) rfl
                                 have q404 := Oom.fuse_cancel _ _ _ _ _ _ q403 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q405 := Oom.fuse_both _ _ _ _ _ _ q404 Oom.dotU (Int.negSucc 144) (Int.ofNat 32) (Int.negSucc 112) rfl
                                 have q407 := Oom.fuse_left _ _ _ _ _ _ q157 q65 (Int.negSucc 1) (Int.negSucc 1) rfl
                                 have q408 := Oom.fuse_left _ _ _ _ _ _ q407 q109 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q409 := Oom.fuse_cancel _ _ _ _ _ _ q408 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q410 := Oom.fuse_both _ _ _ _ _ _ q409 Oom.dotU (Int.negSucc 142) (Int.ofNat 32) (Int.negSucc 110) rfl
                                 have q412 := Oom.fuse_left _ _ _ _ _ _ q403 q109 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q413 := Oom.fuse_left _ _ _ _ _ _ q412 q338 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q414 := Oom.fuse_cancel _ _ _ _ _ _ q413 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q415 := Oom.fuse_both _ _ _ _ _ _ q414 Oom.dotU (Int.negSucc 141) (Int.ofNat 32) (Int.negSucc 109) rfl
                                 have q417 := Oom.fuse_left _ _ _ _ _ _ q412 q290 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q418 := Oom.fuse_cancel _ _ _ _ _ _ q417 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q419 := Oom.fuse_both _ _ _ _ _ _ q418 Oom.dotU (Int.negSucc 132) (Int.ofNat 32) (Int.negSucc 100) rfl
                                 have q421 := Oom.fuse_left _ _ _ _ _ _ q88 q37 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q422 := Oom.fuse_left _ _ _ _ _ _ q421 q65 (Int.negSucc 2) (Int.negSucc 2) rfl
                                 have q423 := Oom.fuse_left _ _ _ _ _ _ q422 q109 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q424 := Oom.fuse_cancel _ _ _ _ _ _ q423 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q425 := Oom.fuse_both _ _ _ _ _ _ q424 Oom.dotU (Int.negSucc 132) (Int.ofNat 32) (Int.negSucc 100) rfl
                                 have q429 := fun (q382 : Oom.Miss false (Oom.dot (Int.ofNat 32) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ)) → False)
                                   (q383 : Oom.Miss true q384 → Oom.Miss true q386 → Oom.Miss true q387 → Oom.Miss true q388 → Oom.Miss true (Oom.dot (Int.negSucc 132) Oom.dotU q389) → Oom.Miss true q391 → Oom.Miss true (Oom.dot
                                   (Int.negSucc 132) Oom.dotU q392) → False) (q393 : Oom.Miss true (Oom.dot (Int.negSucc 112) Oom.dotU q69)) (q394 : Oom.Miss true q113) (q395 : Oom.Miss true q340) (q396 : Oom.Miss true q292)
                                   (q397 : Oom.Miss true q293) (q398 : Oom.Miss true q117) => have q400 := (fun (q399 : Oom.Miss false (Oom.dot (Int.ofNat 32) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ))) =>
                                   q382 q399 :); have q402 := (Oom.weaken true true (Int.negSucc 144) (Int.negSucc 112) q69 rfl q393 :); have q428 := (fun (q401 : Oom.Holds false (Oom.dot (Int.ofNat 32) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L (2 ^ shield 32)) Oom.dotZ))) => have q406 := (Oom.fuse_pos _ _ _ _ _ _ q405 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q393 q401 :);
                                   have q411 := (Oom.fuse_pos _ _ _ _ _ _ q410 rfl rfl rfl true _ q394 q401 :); have q416 := (Oom.fuse_pos _ _ _ _ _ _ q415 rfl rfl rfl true _ q395 q401 :); have q420 := (Oom.fuse_pos _ _ _ _ _ _ q419
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q396 q401 :); have q426 := (Oom.fuse_pos _ _ _ _ _ _ q425 rfl rfl rfl true _ q398 q401 :); (q383 q402 q406 q411 q416 q420
                                   (@Oom.fuse_pos _ _ _ q391 _ q293 (@Oom.fuse_both _ _ _ q390 _ q114 (@Oom.fuse_cancel _ _ _ q114 _ q114 q412 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) _ _ q397 q401) q426 :) :); (Oom.pivot _ _ q400 q428 :)
                                 have q430 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 32))
                                 have q431 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 32) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 32)) Oom.dotZ)) (And.left (Oom.Laws.V_num _ _ (shield_eq 32)))
                                 have q432 := Oom.fuse_cancel _ _ _ _ _ _ q57 (Oom.V (shield 32)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q433 := Oom.fuse_both _ _ _ _ _ _ q432 Oom.dotU (Int.negSucc 31) (Int.ofNat 32) (Int.ofNat 0) rfl
                                 have q434 := Oom.fuse_pos _ _ _ _ _ _ q433 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q431
                                 have q435 := Oom.fuse_left _ _ _ _ _ _ q53 (Oom.V (shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q436 := Oom.fuse_cancel _ _ _ _ _ _ q435 (Oom.L (2 ^ shield 32)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q437 := Oom.fuse_both _ _ _ _ _ _ q436 Oom.dotU (Int.ofNat 0) (Int.ofNat 32) (Int.negSucc 31) (@Eq.refl ℤ (Int.negSucc 31))
                                 have q438 := Oom.fuse_neg _ _ _ _ _ _ q437 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q434
                                 have q439 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) (Oom.dot (Int.ofNat 1) (Oom.V (shield 32)) Oom.dotZ)))) _ q430 q438
                                 let q442 := Oom.dot (Int.negSucc 140) Oom.dotU q389
                                 let q443 := Oom.dot (Int.negSucc 139) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 128) q392)
                                 have q455 := Oom.fuse_left _ _ _ _ _ _ q423 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q456 := Oom.fuse_cancel _ _ _ _ _ _ q455 (Oom.L 128) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q457 := Oom.fuse_both _ _ _ _ _ _ q456 Oom.dotU (Int.negSucc 139) (Int.ofNat 7) (Int.negSucc 132) rfl
                                 have q459 := Oom.fuse_left _ _ _ _ _ _ q417 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q460 := Oom.fuse_cancel _ _ _ _ _ _ q459 (Oom.L 128) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.negSucc 139) (Int.ofNat 7) (Int.negSucc 132) rfl
                                 have q464 := fun (q440 : Oom.Miss false (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 128) Oom.dotZ)) → False)
                                   (q441 : Oom.Miss true q384 → Oom.Miss true q386 → Oom.Miss true q387 → Oom.Miss true q388 → Oom.Miss true q442 → Oom.Miss true q391 → Oom.Miss true q443 → Oom.Miss true (Oom.dot (Int.negSucc 139) Oom.dotU
                                   (Oom.dot (Int.ofNat 1) (Oom.L 128) q389)) → False) (q444 : Oom.Miss true q384) (q445 : Oom.Miss true q386) (q446 : Oom.Miss true q387) (q447 : Oom.Miss true q388) (q448 : Oom.Miss true (Oom.dot
                                   (Int.negSucc 132) Oom.dotU q389)) (q449 : Oom.Miss true q391) (q450 : Oom.Miss true (Oom.dot (Int.negSucc 132) Oom.dotU q392)) => have q452 := (fun (q451 : Oom.Miss false (Oom.dot (Int.ofNat 7) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) (Oom.L 128) Oom.dotZ))) => q440 q451 :); have q454 := (Oom.weaken true true (Int.negSucc 140) (Int.negSucc 132) q389 rfl q448 :); have q463 := (fun (q453 : Oom.Holds false (Oom.dot
                                   (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 128) Oom.dotZ))) => have q458 := (Oom.fuse_pos _ _ _ _ _ _ q457 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q450 q453 :);
                                   have q462 := (Oom.fuse_pos _ _ _ _ _ _ q461 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q448 q453 :); (q441 q444 q445 q446 q447 q454 q449 q458 q462 :) :);
                                   (Oom.pivot _ _ q452 q463 :)
                                 have q465 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 128) 7 (@Eq.refl Bool true)
                                 let q467 := Oom.L (Nat.clog 2 q14)
                                 let q468 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q467 q347)
                                 let q470 := Oom.dot (Int.ofNat 1) (Oom.L 128) q390
                                 have q481 := Oom.fuse_right _ _ _ _ _ _ q412 q290 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q482 := Oom.fuse_left _ _ _ _ _ _ q481 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q483 := Oom.fuse_left _ _ _ _ _ _ q482 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q484 := Oom.fuse_cancel _ _ _ _ _ _ q483 q467 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q485 := Oom.fuse_both _ _ _ _ _ _ q484 Oom.dotU (Int.negSucc 139) (Int.ofNat 0) (Int.negSucc 139) rfl
                                 have q489 := fun (q466 : Oom.Miss false q468 → False)
                                   (q469 : Oom.Miss true q384 → Oom.Miss true q386 → Oom.Miss true q387 → Oom.Miss true q388 → Oom.Miss true q442 → Oom.Miss true q391 → Oom.Miss true q443 → Oom.Miss true (Oom.dot (Int.negSucc 139) Oom.dotU
                                   (Oom.dot (Int.ofNat 1) q467 q470)) → False) (q471 : Oom.Miss true q384) (q472 : Oom.Miss true q386) (q473 : Oom.Miss true q387) (q474 : Oom.Miss true q388) (q475 : Oom.Miss true q442)
                                   (q476 : Oom.Miss true q391) (q477 : Oom.Miss true q443) (q478 : Oom.Miss true (Oom.dot (Int.negSucc 139) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 128) q389))) => have q487 := (fun
                                   (q480 : Oom.Holds false q468) => have q486 := (Oom.fuse_pos _ _ _ _ _ _ q485 rfl rfl rfl true _ q478 q480 :); (q469 q471 q472 q473 q474 q475 q476 q477 q486 :) :);
                                   (Oom.pivot _ _ (fun (q479 : Oom.Miss false q468) => q466 q479) q487 :)
                                 let q491 := Oom.L q15
                                 let q492 := Oom.dot (Int.negSucc 140) Oom.dotU (Oom.dot (Int.ofNat 1) q491 q470)
                                 have q505 := Oom.fuse_right _ _ _ _ _ _ q330 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q506 := Oom.fuse_right _ _ _ _ _ _ q505 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q507 := Oom.fuse_cancel _ _ _ _ _ _ q506 q491 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q508 := Oom.fuse_both _ _ _ _ _ _ q507 Oom.dotU (Int.ofNat 1) (Int.negSucc 140) (Int.negSucc 139) (@Eq.refl ℤ (Int.negSucc 139))
                                 have q510 := Oom.fuse_right _ _ _ _ _ _ q314 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q511 := Oom.fuse_right _ _ _ _ _ _ q510 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q512 := Oom.fuse_left _ _ _ _ _ _ q511 q467 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q513 := Oom.fuse_cancel _ _ _ _ _ _ q512 q491 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q514 := Oom.fuse_both _ _ _ _ _ _ q513 Oom.dotU (Int.ofNat 1) (Int.negSucc 140) (Int.negSucc 139) rfl
                                 have q517 := fun (q490 : Oom.Miss true q384 → Oom.Miss true q386 → Oom.Miss true q387 → Oom.Miss true q388 → Oom.Miss true q442 → Oom.Miss true q492 → Oom.Miss true q391 → False) (q493 : Oom.Miss false
                                   (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q491 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q491 (Oom.dot
                                   (Int.ofNat 1) q467 Oom.dotZ))) → False) (q494 : Oom.Miss true q384) (q495 : Oom.Miss true q386) (q496 : Oom.Miss true q387) (q497 : Oom.Miss true q388) (q498 : Oom.Miss true q442)
                                   (q499 : Oom.Miss true q391) (q500 : Oom.Miss true q443) (q501 : Oom.Miss true (Oom.dot (Int.negSucc 139) Oom.dotU (Oom.dot (Int.ofNat 1) q467 q470))) => have q503 := (fun (q502 : Oom.Miss true q492) =>
                                   q490 q494 q495 q496 q497 q498 q502 q499 :); have q516 := (fun (q504 : Oom.Holds true q492) => have q509 := (Oom.fuse_pos _ _ _ _ _ _ q508 rfl rfl rfl false _ q500 q504 :);
                                   have q515 := (Oom.fuse_pos _ _ _ _ _ _ q514 rfl rfl rfl false _ q501 q504 :); (q493 q509 q515 :) :); (Oom.pivot _ _ q503 q516 :)
                                 let q519 := Oom.L q16
                                 let q520 := Oom.dot (Int.negSucc 140) Oom.dotU (Oom.dot (Int.ofNat 1) q519 q390)
                                 have q532 := Oom.fuse_left _ _ _ _ _ _ q510 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q533 := Oom.fuse_left _ _ _ _ _ _ q532 q491 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q534 := Oom.fuse_cancel _ _ _ _ _ _ q533 q519 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q535 := Oom.fuse_both _ _ _ _ _ _ q534 Oom.dotU (Int.ofNat 0) (Int.negSucc 140) (Int.negSucc 140) (@Eq.refl ℤ (Int.negSucc 140))
                                 have q539 := fun (q518 : Oom.Miss true q384 → Oom.Miss true q386 → Oom.Miss true q387 → Oom.Miss true q388 → Oom.Miss true q520 → Oom.Miss true q442 → False) (q521 : Oom.Miss false (Oom.dot
                                   (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q519 (Oom.dot (Int.ofNat 1) q491 (Oom.dot (Int.ofNat 1) (Oom.L 128) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q519 Oom.dotZ)) → False) (q522 : Oom.Miss true q384) (q523 : Oom.Miss true q386) (q524 : Oom.Miss true q387) (q525 : Oom.Miss true q388) (q526 : Oom.Miss true q442)
                                   (q527 : Oom.Miss true q492) (q528 : Oom.Miss true q391) => have q530 := (fun (q529 : Oom.Miss true q520) => q518 q522 q523 q524 q525 q529 q526 :); have q538 := (fun (q531 : Oom.Holds true q520) =>
                                   have q536 := (Oom.fuse_pos _ _ _ _ _ _ q535 rfl rfl rfl false _ q527 q531 :); (q521 q536 (@Oom.fuse_pos _ _ _ _ q520 q391 (@Oom.fuse_both _ _ _ _ _ q390 (@Oom.fuse_cancel _ _ _ _ q390 q390 q510 q519 _ _
                                   (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q528 q531) :) :); (Oom.pivot _ _ q530 q538 :)
                                 let q541 := Oom.L q17
                                 let q542 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q541 (Oom.dot (Int.ofNat 1) q519 Oom.dotZ))
                                 let q544 := Oom.dot (Int.negSucc 140) Oom.dotU (Oom.dot (Int.ofNat 1) q541 q390)
                                 have q553 := Oom.fuse_left _ _ _ _ _ _ q412 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q554 := Oom.fuse_right _ _ _ _ _ _ q553 q519 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q555 := Oom.fuse_cancel _ _ _ _ _ _ q554 q541 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q556 := Oom.fuse_both _ _ _ _ _ _ q555 Oom.dotU (Int.negSucc 140) (Int.ofNat 0) (Int.negSucc 140) (@Eq.refl ℤ (Int.negSucc 140))
                                 have q560 := fun (q540 : Oom.Miss false q542 → False) (q543 : Oom.Miss true q384 → Oom.Miss true q386 → Oom.Miss true q387 → Oom.Miss true q388 → Oom.Miss true q544 → Oom.Miss true q442 → False)
                                   (q545 : Oom.Miss true q384) (q546 : Oom.Miss true q386) (q547 : Oom.Miss true q387) (q548 : Oom.Miss true q388) (q549 : Oom.Miss true q520) (q550 : Oom.Miss true q442) => have q558 := (fun
                                   (q552 : Oom.Holds false q542) => have q557 := (Oom.fuse_pos _ _ _ _ _ _ q556 rfl rfl rfl true _ q549 q552 :); (q543 q545 q546 q547 q548 q557 q550 :) :);
                                   (Oom.pivot _ _ (fun (q551 : Oom.Miss false q542) => q540 q551) q558 :)
                                 have q561 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q17))
                                 have q562 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                 have q563 := Oom.fuse_left _ _ _ _ _ _ q53 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q564 := Oom.fuse_cancel _ _ _ _ _ _ q563 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q565 := Oom.fuse_both _ _ _ _ _ _ q564 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q566 := Oom.fuse_cancel _ _ _ _ _ _ q57 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q567 := Oom.fuse_both _ _ _ _ _ _ q566 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                 have q568 := Oom.fuse_pos _ _ _ _ _ _ q567 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                 have q569 := Oom.fuse_neg _ _ _ _ _ _ q565 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q568
                                 have q570 := Oom.fuse_both _ _ _ _ _ _ q566 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q571 := Oom.fuse_pos _ _ _ _ _ _ q570 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                 have q572 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q571
                                 have q573 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q562) q569 q572
                                 have q574 := Oom.fuse_cancel _ _ _ _ _ _ q57 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q575 := Oom.fuse_both _ _ _ _ _ _ q574 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q576 := Oom.fuse_pos _ _ _ _ _ _ q575 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q573)
                                 have q577 := Oom.FM.Forward.constImp (Oom.Miss false q542) _ q576
                                 have q578 := Oom.FM.Forward.lift2 (Oom.Miss false q542) _ _ (And.right q561) (@Oom.FM.Forward.trivialImp _) q577
                                 let q580 := Oom.L (width (Fin q14))
                                 let q581 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q580 q347)
                                 have q594 := fun (q579 : Oom.Miss false q581 → False) (q582 : Oom.Miss true q384 → Oom.Miss true q386 → Oom.Miss true q387 → Oom.Miss true q388 → Oom.Miss true q544 → Oom.Miss true (Oom.dot
                                   (Int.negSucc 140) Oom.dotU (Oom.dot (Int.ofNat 1) q580 q390)) → False) (q583 : Oom.Miss true q384) (q584 : Oom.Miss true q386) (q585 : Oom.Miss true q387) (q586 : Oom.Miss true q388)
                                   (q587 : Oom.Miss true q544) (q588 : Oom.Miss true q442) => have q592 := (fun (q590 : Oom.Holds false q581) => q582 q583 q584 q585 q586 q587 (@Oom.fuse_pos _ _ _ _ q581 q442 (@Oom.fuse_both _ _ _ _ _ q389
                                   (@Oom.fuse_cancel _ _ _ q390 q347 q389 q482 q580 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 140))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q588 q590) :);
                                   (Oom.pivot _ _ (fun (q589 : Oom.Miss false q581) => q579 q589) q592 :)
                                 have q595 := Oom.fuse_right _ _ _ _ _ _ q53 q290 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q596 := Oom.fuse_left _ _ _ _ _ _ q595 q467 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q597 := Oom.fuse_cancel _ _ _ _ _ _ q596 q580 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q598 := Oom.fuse_both _ _ _ _ _ _ q597 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q599 := Oom.FM.Forward.toHolds _ q468 (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.C.two _)))
                                 have q600 := Oom.fuse_cancel _ _ _ _ _ _ q57 q290 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q601 := Oom.fuse_cancel _ _ _ _ _ _ q600 q467 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q602 := Oom.fuse_both _ _ _ _ _ _ q601 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q603 := Oom.fuse_pos _ _ _ _ _ _ q602 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q599
                                 have q604 := Oom.fuse_neg _ _ _ _ _ _ q598 rfl rfl rfl false false q603
                                 have q605 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q580 (Oom.dot (Int.ofNat 1) q467 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                                   (@width_fin q14))) q604
                                 let q607 := Oom.L q18
                                 let q608 := Oom.dot (Int.negSucc 141) Oom.dotU (Oom.dot (Int.ofNat 1) q607 q390)
                                 have q619 := Oom.fuse_left _ _ _ _ _ _ q510 q541 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q620 := Oom.fuse_cancel _ _ _ _ _ _ q619 q607 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q621 := Oom.fuse_both _ _ _ _ _ _ q620 Oom.dotU (Int.ofNat 1) (Int.negSucc 141) (Int.negSucc 140) (@Eq.refl ℤ (Int.negSucc 140))
                                 have q623 := Oom.fuse_left _ _ _ _ _ _ q510 q580 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q624 := Oom.fuse_cancel _ _ _ _ _ _ q623 q607 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q625 := Oom.fuse_both _ _ _ _ _ _ q624 Oom.dotU (Int.ofNat 1) (Int.negSucc 141) (Int.negSucc 140) (@Eq.refl ℤ (Int.negSucc 140))
                                 have q628 := fun (q606 : Oom.Miss true q384 → Oom.Miss true q386 → Oom.Miss true q387 → Oom.Miss true q608 → Oom.Miss true q388 → False) (q609 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q607 (Oom.dot (Int.ofNat 1) q541 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q607 (Oom.dot (Int.ofNat 1) q580 Oom.dotZ))) → False)
                                   (q610 : Oom.Miss true q384) (q611 : Oom.Miss true q386) (q612 : Oom.Miss true q387) (q613 : Oom.Miss true q388) (q614 : Oom.Miss true q544) (q615 : Oom.Miss true (Oom.dot (Int.negSucc 140) Oom.dotU
                                   (Oom.dot (Int.ofNat 1) q580 q390))) => have q617 := (fun (q616 : Oom.Miss true q608) => q606 q610 q611 q612 q616 q613 :); have q627 := (fun (q618 : Oom.Holds true q608) =>
                                   have q622 := (Oom.fuse_pos _ _ _ _ _ _ q621 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q614 q618 :); have q626 := (Oom.fuse_pos _ _ _ _ _ _ q625 (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q615 q618 :); (q609 q622 q626 :) :); (Oom.pivot _ _ q617 q627 :)
                                 let q630 := Oom.L q19
                                 let q631 := Oom.dot (Int.negSucc 142) Oom.dotU (Oom.dot (Int.ofNat 1) q630 q390)
                                 have q641 := Oom.fuse_left _ _ _ _ _ _ q510 q607 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q642 := Oom.fuse_cancel _ _ _ _ _ _ q641 q630 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q643 := Oom.fuse_both _ _ _ _ _ _ q642 Oom.dotU (Int.ofNat 1) (Int.negSucc 142) (Int.negSucc 141) (@Eq.refl ℤ (Int.negSucc 141))
                                 have q645 := Oom.fuse_left _ _ _ _ _ _ q314 q338 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q646 := Oom.fuse_right _ _ _ _ _ _ q645 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q647 := Oom.fuse_cancel _ _ _ _ _ _ q646 q630 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q648 := Oom.fuse_both _ _ _ _ _ _ q647 Oom.dotU (Int.ofNat 1) (Int.negSucc 142) (Int.negSucc 141) (@Eq.refl ℤ (Int.negSucc 141))
                                 have q651 := fun (q629 : Oom.Miss true q384 → Oom.Miss true q386 → Oom.Miss true q387 → Oom.Miss true q631 → False) (q632 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q630
                                   (Oom.dot (Int.ofNat 1) q607 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q630 (Oom.dot (Int.ofNat 1) q338 Oom.dotZ))) → False) (q633 : Oom.Miss true q384)
                                   (q634 : Oom.Miss true q386) (q635 : Oom.Miss true q387) (q636 : Oom.Miss true q608) (q637 : Oom.Miss true q388) => have q639 := (fun (q638 : Oom.Miss true q631) => q629 q633 q634 q635 q638 :);
                                   have q650 := (fun (q640 : Oom.Holds true q631) => have q644 := (Oom.fuse_pos _ _ _ _ _ _ q643 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q636 q640 :);
                                   have q649 := (Oom.fuse_pos _ _ _ _ _ _ q648 rfl rfl rfl false _ q637 q640 :); (q632 q644 q649 :) :); (Oom.pivot _ _ q639 q650 :)
                                 let q653 := q64 + q19
                                 let q654 := Oom.L q653
                                 let q655 := Oom.dot (Int.negSucc 143) Oom.dotU (Oom.dot (Int.ofNat 1) q654 q390)
                                 have q664 := Oom.fuse_right _ _ _ _ _ _ q323 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q665 := Oom.fuse_cancel _ _ _ _ _ _ q664 q654 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q666 := Oom.fuse_both _ _ _ _ _ _ q665 Oom.dotU (Int.ofNat 1) (Int.negSucc 143) (Int.negSucc 142) (@Eq.refl ℤ (Int.negSucc 142))
                                 have q668 := Oom.fuse_left _ _ _ _ _ _ q510 q630 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q669 := Oom.fuse_cancel _ _ _ _ _ _ q668 q654 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q670 := Oom.fuse_both _ _ _ _ _ _ q669 Oom.dotU (Int.ofNat 1) (Int.negSucc 143) (Int.negSucc 142) (@Eq.refl ℤ (Int.negSucc 142))
                                 have q673 := fun (q652 : Oom.Miss true q384 → Oom.Miss true q655 → Oom.Miss true q386 → False) (q656 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q654 q66)) → Oom.Miss false
                                   (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q654 (Oom.dot (Int.ofNat 1) q630 Oom.dotZ))) → False) (q657 : Oom.Miss true q384) (q658 : Oom.Miss true q386) (q659 : Oom.Miss true q387)
                                   (q660 : Oom.Miss true q631) => have q662 := (fun (q661 : Oom.Miss true q655) => q652 q657 q661 q658 :); have q672 := (fun (q663 : Oom.Holds true q655) => have q667 := (Oom.fuse_pos _ _ _ _ _ _ q666
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q659 q663 :); have q671 := (Oom.fuse_pos _ _ _ _ _ _ q670 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) false _ q660 q663 :); (q656 q667 q671 :) :); (Oom.pivot _ _ q662 q672 :)
                                 let q675 := Oom.L (q108 * q653)
                                 let q676 := Oom.dot (Int.negSucc 143) Oom.dotU (Oom.dot (Int.ofNat 1) q675 q385)
                                 let q678 := Oom.dot (Int.ofNat 1) q109 Oom.dotZ
                                 have q685 := Oom.fuse_left _ _ _ _ _ _ q313 q109 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q686 := Oom.fuse_right _ _ _ _ _ _ q685 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q687 := Oom.fuse_left _ _ _ _ _ _ q686 q654 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q688 := Oom.fuse_cancel _ _ _ _ _ _ q687 q675 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q689 := Oom.fuse_both _ _ _ _ _ _ q688 Oom.dotU (Int.ofNat 0) (Int.negSucc 143) (Int.negSucc 143) rfl
                                 have q691 := Oom.fuse_right _ _ _ _ _ _ q313 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q692 := Oom.fuse_cancel _ _ _ _ _ _ q691 q675 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q693 := Oom.fuse_both _ _ _ _ _ _ q692 Oom.dotU (Int.negSucc 0) (Int.negSucc 143) (Int.negSucc 144) rfl
                                 have q696 := fun (q674 : Oom.Miss true q676 → Oom.Miss true q384 → False) (q677 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q675 (Oom.dot
                                   (Int.ofNat 1) q654 q678))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q675 Oom.dotZ)) → False) (q679 : Oom.Miss true q384) (q680 : Oom.Miss true q655)
                                   (q681 : Oom.Miss true q386) => have q683 := (fun (q682 : Oom.Miss true q676) => q674 q682 q679 :); have q695 := (fun (q684 : Oom.Holds true q676) =>
                                   have q690 := (Oom.fuse_pos _ _ _ _ _ _ q689 rfl rfl rfl false _ q680 q684 :); have q694 := (Oom.fuse_pos _ _ _ _ _ _ q693 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) false _ q681 q684 :); (q677 q690 q694 :) :); (Oom.pivot _ _ q683 q695 :)
                                 let q698 := Oom.L q20
                                 let q699 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q698 (Oom.dot (Int.ofNat 1) q675 Oom.dotZ))
                                 have q705 := Oom.fuse_left _ _ _ _ _ _ q403 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q706 := Oom.fuse_right _ _ _ _ _ _ q705 q675 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q707 := Oom.fuse_cancel _ _ _ _ _ _ q706 q698 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q708 := Oom.fuse_both _ _ _ _ _ _ q707 Oom.dotU (Int.negSucc 143) (Int.ofNat 0) (Int.negSucc 143) (@Eq.refl ℤ (Int.negSucc 143))
                                 have q712 := fun (q697 : Oom.Miss false q699 → False) (q700 : Oom.Miss true (Oom.dot (Int.negSucc 143) Oom.dotU (Oom.dot (Int.ofNat 1) q698 q385)) → Oom.Miss true q384 → False) (q701 : Oom.Miss true q676)
                                   (q702 : Oom.Miss true q384) => have q710 := (fun (q704 : Oom.Holds false q699) => have q709 := (Oom.fuse_pos _ _ _ _ _ _ q708 rfl rfl rfl true _ q701 q704 :); (q700 q709 q702 :) :);
                                   (Oom.pivot _ _ (fun (q703 : Oom.Miss false q699) => q697 q703) q710 :)
                                 let q714 := Oom.L q21
                                 let q715 := Oom.dot (Int.negSucc 143) Oom.dotU (Oom.dot (Int.ofNat 1) q714 q69)
                                 have q721 := Oom.fuse_left _ _ _ _ _ _ q313 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q722 := Oom.fuse_left _ _ _ _ _ _ q721 q698 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q723 := Oom.fuse_cancel _ _ _ _ _ _ q722 q714 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q724 := Oom.fuse_both _ _ _ _ _ _ q723 Oom.dotU (Int.ofNat 0) (Int.negSucc 143) (Int.negSucc 143) (@Eq.refl ℤ (Int.negSucc 143))
                                 have q729 := fun (q713 : Oom.Miss true q715 → False) (q716 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q714 (Oom.dot (Int.ofNat 1) q698 (Oom.dot (Int.ofNat 1) (Oom.L
                                   (2 ^ shield 32)) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q714 Oom.dotZ)) → False) (q717 : Oom.Miss true (Oom.dot (Int.negSucc 143) Oom.dotU (Oom.dot
                                   (Int.ofNat 1) q698 q385))) (q718 : Oom.Miss true q384) => have q727 := (fun (q720 : Oom.Holds true q715) => have q725 := (Oom.fuse_pos _ _ _ _ _ _ q724 rfl rfl rfl false _ q717 q720 :); (q716 q725
                                   (@Oom.fuse_pos _ _ _ _ q715 q384 (@Oom.fuse_both _ _ _ _ _ q69 (@Oom.fuse_cancel _ _ _ _ q69 q69 q313 q714 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) _ _ q718 q720) :) :); (Oom.pivot _ _ (fun (q719 : Oom.Miss true q715) => q713 q719) q727 :)
                                 let q731 := Oom.L q23
                                 let q732 := Oom.dot (Int.ofNat 1) q714 Oom.dotZ
                                 let q733 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q731 q732)
                                 have q738 := Oom.fuse_right _ _ _ _ _ _ q403 q714 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q739 := Oom.fuse_cancel _ _ _ _ _ _ q738 q731 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q740 := Oom.fuse_both _ _ _ _ _ _ q739 Oom.dotU (Int.negSucc 143) (Int.ofNat 0) (Int.negSucc 143) (@Eq.refl ℤ (Int.negSucc 143))
                                 have q744 := fun (q730 : Oom.Miss false q733 → False) (q734 : Oom.Miss true (Oom.dot (Int.negSucc 143) Oom.dotU (Oom.dot (Int.ofNat 1) q731 q69)) → False) (q735 : Oom.Miss true q715) => have q742 := (fun
                                   (q737 : Oom.Holds false q733) => have q741 := (Oom.fuse_pos _ _ _ _ _ _ q740 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q735 q737 :); (q734 q741 :) :);
                                   (Oom.pivot _ _ (fun (q736 : Oom.Miss false q733) => q730 q736) q742 :)
                                 have q745 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q23))
                                 have q746 := Oom.fuse_right _ _ _ _ _ _ q53 q714 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 let q747 := Oom.L q22
                                 have q748 := Oom.fuse_left _ _ _ _ _ _ q746 q747 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q749 := Oom.fuse_cancel _ _ _ _ _ _ q748 q731 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q750 := Oom.fuse_both _ _ _ _ _ _ q749 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q751 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q22))
                                 have q752 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q13))
                                 have q753 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q12))
                                 have q754 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q11))
                                 let q755 := Nat.card (Fin (Nat.card ι)) * peak fun (i : Fin (Nat.card ι)) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
                                 have q756 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q755))
                                 have q758 := fun (q757 : Fin (Nat.card ι)) => Nat.le_refl (0 + 0)
                                 have q759 := Oom.fuse_left _ _ _ _ _ _ q53 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q760 := Oom.L (peak fun (i : Fin (Nat.card ι)) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))
                                 have q761 := Oom.fuse_cancel _ _ _ _ _ _ q759 q760 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q762 := Oom.fuse_both _ _ _ _ _ _ q761 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q763 := Oom.fuse_both _ _ _ _ _ _ q574 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                 have q764 := Oom.fuse_pos _ _ _ _ _ _ q763 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q573)
                                 have q765 := Oom.fuse_neg _ _ _ _ _ _ q762 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q764
                                 have q766 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q760 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat
                                   (nat_lit 0) + OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q758)) q765
                                 have q767 := Oom.fuse_cancel _ _ _ _ _ _ q57 q760 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q768 := Oom.fuse_both _ _ _ _ _ _ q767 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q769 := Oom.fuse_pos _ _ _ _ _ _ q768 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q766)
                                 let q770 := Oom.L q755
                                 let q771 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q770 Oom.dotZ)
                                 have q772 := Oom.FM.Forward.constImp (Oom.Miss false q771) _ q769
                                 have q773 := Oom.FM.Forward.lift2 (Oom.Miss false q771) _ _ (And.right q756) (@Oom.FM.Forward.trivialImp _) q772
                                 have q774 := Oom.fuse_cancel _ _ _ _ _ _ q57 q770 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q775 := Oom.fuse_both _ _ _ _ _ _ q774 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                 have q776 := Oom.fuse_pos _ _ _ _ _ _ q775 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q773)
                                 have q777 := Oom.fuse_left _ _ _ _ _ _ q53 q770 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q778 := @Oom.L (@Finset.sum (Fin (Nat.card ι)) ℕ _ (@Finset.univ (Fin (Nat.card ι)) (Fintype.ofFinite (Fin (Nat.card ι)))) (fun i => 0 + 0))
                                 have q779 := Oom.fuse_cancel _ _ _ _ _ _ q777 q778 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q780 := Oom.fuse_both _ _ _ _ _ _ q779 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q781 := Oom.fuse_neg _ _ _ _ _ _ q780 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q776
                                 have q782 := @Oom.sum_bound (Fin (Nat.card ι)) (Fintype.ofFinite (Fin (Nat.card ι))) (fun i => 0 + 0)
                                 have q783 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q778 (Oom.dot (Int.ofNat 1) q770 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q782) q781
                                 have q784 := Oom.fuse_cancel _ _ _ _ _ _ q57 q778 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q785 := Oom.fuse_both _ _ _ _ _ _ q784 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                 have q786 := Oom.fuse_pos _ _ _ _ _ _ q785 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q783)
                                 have q787 := Oom.fuse_left _ _ _ _ _ _ q53 q778 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q788 := Oom.L (tally fun (i : Fin (Nat.card ι)) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))
                                 have q789 := Oom.fuse_cancel _ _ _ _ _ _ q787 q788 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q790 := Oom.fuse_both _ _ _ _ _ _ q789 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q791 := Oom.fuse_neg _ _ _ _ _ _ q790 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q786
                                 have q792 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q788 (Oom.dot (Int.ofNat (nat_lit 1)) q778 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                   (@Oom.eq_le _ _ rfl)) q791
                                 have q793 := Oom.fuse_cancel _ _ _ _ _ _ q57 q788 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q794 := Oom.fuse_both _ _ _ _ _ _ q793 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q795 := Oom.fuse_pos _ _ _ _ _ _ q794 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q792)
                                 let q796 := Oom.L q11
                                 have q797 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q796 Oom.dotZ))) _ q795
                                 have q798 := Oom.fuse_cancel _ _ _ _ _ _ q563 q796 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q799 := Oom.fuse_both _ _ _ _ _ _ q798 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q800 := Oom.fuse_neg _ _ _ _ _ _ q799 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q568
                                 have q801 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q796 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q754) q800 q797
                                 have q802 := Oom.fuse_cancel _ _ _ _ _ _ q57 q796 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q803 := Oom.fuse_both _ _ _ _ _ _ q802 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q804 := Oom.fuse_pos _ _ _ _ _ _ q803 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q801)
                                 let q805 := Oom.L q12
                                 have q806 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q805 Oom.dotZ))) _ q804
                                 have q807 := Oom.fuse_cancel _ _ _ _ _ _ q563 q805 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q808 := Oom.fuse_both _ _ _ _ _ _ q807 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q809 := Oom.fuse_neg _ _ _ _ _ _ q808 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q568
                                 have q810 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q805 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q753) q809 q806
                                 have q811 := Oom.fuse_cancel _ _ _ _ _ _ q57 q805 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q812 := Oom.fuse_both _ _ _ _ _ _ q811 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                 have q813 := Oom.fuse_pos _ _ _ _ _ _ q812 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q810)
                                 have q814 := Oom.fuse_left _ _ _ _ _ _ q53 q805 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q815 := Oom.L q13
                                 have q816 := Oom.fuse_cancel _ _ _ _ _ _ q814 q815 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q817 := Oom.fuse_both _ _ _ _ _ _ q816 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q818 := Oom.fuse_neg _ _ _ _ _ _ q817 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q813
                                 have q819 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
                                 have q820 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
                                 let q821 := Nat.card (Fin (Nat.card κ)) * peak fun (i : Fin (Nat.card κ)) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)
                                 have q822 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q821))
                                 have q824 := fun (q823 : Fin (Nat.card κ)) => Nat.le_refl (0 + 0)
                                 let q825 := Oom.L (peak fun (i : Fin (Nat.card κ)) => OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0))
                                 have q826 := Oom.fuse_cancel _ _ _ _ _ _ q759 q825 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q827 := Oom.fuse_both _ _ _ _ _ _ q826 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q828 := Oom.fuse_neg _ _ _ _ _ _ q827 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q764
                                 have q829 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q825 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat
                                   (nat_lit 0) + OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q824)) q828
                                 have q830 := Oom.fuse_cancel _ _ _ _ _ _ q57 q825 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q831 := Oom.fuse_both _ _ _ _ _ _ q830 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q832 := Oom.fuse_pos _ _ _ _ _ _ q831 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q829)
                                 let q833 := Oom.L q821
                                 let q834 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q833 Oom.dotZ)
                                 have q835 := Oom.FM.Forward.constImp (Oom.Miss false q834) _ q832
                                 have q836 := Oom.FM.Forward.lift2 (Oom.Miss false q834) _ _ (And.right q822) (@Oom.FM.Forward.trivialImp _) q835
                                 have q837 := Oom.fuse_cancel _ _ _ _ _ _ q57 q833 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q838 := Oom.fuse_both _ _ _ _ _ _ q837 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                 have q839 := Oom.fuse_pos _ _ _ _ _ _ q838 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q836)
                                 have q840 := Oom.fuse_left _ _ _ _ _ _ q53 q833 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q841 := @Oom.L (@Finset.sum (Fin (Nat.card κ)) ℕ _ (@Finset.univ (Fin (Nat.card κ)) (Fintype.ofFinite (Fin (Nat.card κ)))) (fun i => 0 + 0))
                                 have q842 := Oom.fuse_cancel _ _ _ _ _ _ q840 q841 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q843 := Oom.fuse_both _ _ _ _ _ _ q842 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q844 := Oom.fuse_neg _ _ _ _ _ _ q843 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q839
                                 have q845 := @Oom.sum_bound (Fin (Nat.card κ)) (Fintype.ofFinite (Fin (Nat.card κ))) (fun i => 0 + 0)
                                 have q846 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q841 (Oom.dot (Int.ofNat 1) q833 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q845) q844
                                 have q847 := Oom.fuse_cancel _ _ _ _ _ _ q57 q841 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q848 := Oom.fuse_both _ _ _ _ _ _ q847 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                 have q849 := Oom.fuse_pos _ _ _ _ _ _ q848 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q846)
                                 have q850 := Oom.fuse_left _ _ _ _ _ _ q53 q841 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q851 := Oom.L q7
                                 have q852 := Oom.fuse_cancel _ _ _ _ _ _ q850 q851 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q853 := Oom.fuse_both _ _ _ _ _ _ q852 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q854 := Oom.fuse_neg _ _ _ _ _ _ q853 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q849
                                 have q855 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q851 (Oom.dot (Int.ofNat 1) q841 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q7 _ (@Oom.eq_le q7 _ rfl)) q854
                                 have q856 := Oom.fuse_cancel _ _ _ _ _ _ q57 q851 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q857 := Oom.fuse_both _ _ _ _ _ _ q856 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q858 := Oom.fuse_pos _ _ _ _ _ _ q857 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q855)
                                 have q859 := Oom.fuse_left _ _ _ _ _ _ q53 q851 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q860 := Oom.L q8
                                 have q861 := Oom.fuse_cancel _ _ _ _ _ _ q859 q860 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q862 := Oom.fuse_both _ _ _ _ _ _ q861 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q863 := Oom.fuse_neg _ _ _ _ _ _ q862 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q858
                                 have q864 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q860 (Oom.dot (Int.ofNat 1) q851 Oom.dotZ)))) _ _ (And.right q820) q863
                                   (@Oom.FM.Forward.constImp _ _ q571)
                                 have q865 := Oom.fuse_cancel _ _ _ _ _ _ q57 q860 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q866 := Oom.fuse_both _ _ _ _ _ _ q865 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q867 := Oom.fuse_pos _ _ _ _ _ _ q866 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q864)
                                 let q868 := Oom.L q9
                                 have q869 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q868 Oom.dotZ))) _ q867
                                 have q870 := Oom.fuse_cancel _ _ _ _ _ _ q563 q868 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q871 := Oom.fuse_both _ _ _ _ _ _ q870 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q872 := Oom.fuse_neg _ _ _ _ _ _ q871 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q568
                                 have q873 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q868 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q819) q872 q869
                                 have q874 := Oom.fuse_cancel _ _ _ _ _ _ q57 q868 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q875 := Oom.fuse_both _ _ _ _ _ _ q874 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q876 := Oom.fuse_pos _ _ _ _ _ _ q875 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q873)
                                 have q877 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q815 Oom.dotZ))) _ q876
                                 have q878 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q815 (Oom.dot (Int.ofNat 1) q805 Oom.dotZ)))) _ _ (And.right q752) q818 q877
                                 have q879 := Oom.fuse_cancel _ _ _ _ _ _ q57 q815 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q880 := Oom.fuse_both _ _ _ _ _ _ q879 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q881 := Oom.fuse_pos _ _ _ _ _ _ q880 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q878)
                                 let q882 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q747 q732)
                                 have q883 := Oom.FM.Forward.constImp (Oom.Miss false q882) _ q881
                                 have q884 := Oom.FM.Forward.lift2 (Oom.Miss false q882) _ _ (And.right q751) (@Oom.FM.Forward.trivialImp _) q883
                                 have q885 := Oom.fuse_cancel _ _ _ _ _ _ q57 q714 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q886 := Oom.fuse_cancel _ _ _ _ _ _ q885 q747 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q887 := Oom.fuse_both _ _ _ _ _ _ q886 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q888 := Oom.fuse_pos _ _ _ _ _ _ q887 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q884)
                                 have q889 := Oom.fuse_neg _ _ _ _ _ _ q750 rfl rfl rfl false false q888
                                 have q890 := @Eq.refl ℕ (@Finset.sum κ ℕ _ (@Finset.univ κ (Fintype.ofFinite κ)) (fun i => 0))
                                 have q891 := Oom.eq_le (tally fun (i : κ) => OfNat.ofNat (nat_lit 0)) _ q890
                                 have q892 := @Oom.sum_bound κ (Fintype.ofFinite κ) (fun i => 0)
                                 have q893 := @Eq.refl ℕ (Nat.card κ * peak fun (i : κ) => OfNat.ofNat (nat_lit 0))
                                 have q894 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q893))
                                 have q896 := Oom.Laws.L_leRow _ _ (peak_le (fun (q895 : κ) => Nat.le_refl 0))
                                 let q897 := Oom.L (peak fun (i : κ) => OfNat.ofNat (nat_lit 0))
                                 have q898 := Oom.fuse_cancel _ _ _ _ _ _ q563 q897 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q899 := Oom.fuse_both _ _ _ _ _ _ q898 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q900 := Oom.fuse_neg _ _ _ _ _ _ q899 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q568
                                 have q901 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q897 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat
                                   (nat_lit 0))) Oom.dotZ)))) _ q896 q900
                                 have q902 := Oom.fuse_cancel _ _ _ _ _ _ q57 q897 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q903 := Oom.fuse_both _ _ _ _ _ _ q902 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q904 := Oom.fuse_pos _ _ _ _ _ _ q903 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q901)
                                 let q905 := Oom.L (Nat.card κ * peak fun (i : κ) => OfNat.ofNat (nat_lit 0))
                                 let q906 := Oom.dot (Int.negSucc (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q905 Oom.dotZ)
                                 have q907 := Oom.FM.Forward.constImp (Oom.Miss false q906) _ q904
                                 have q908 := Oom.FM.Forward.lift2 (Oom.Miss false q906) _ _ q894 (@Oom.FM.Forward.trivialImp _) q907
                                 have q909 := Oom.fuse_cancel _ _ _ _ _ _ q57 q905 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q910 := Oom.fuse_both _ _ _ _ _ _ q909 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q911 := Oom.fuse_pos _ _ _ _ _ _ q910 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q908)
                                 have q912 := Oom.fuse_left _ _ _ _ _ _ q53 q905 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q913 := @Oom.L (@Finset.sum κ ℕ _ (@Finset.univ κ (Fintype.ofFinite κ)) (fun i => 0))
                                 have q914 := Oom.fuse_cancel _ _ _ _ _ _ q912 q913 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q915 := Oom.fuse_both _ _ _ _ _ _ q914 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q916 := Oom.fuse_neg _ _ _ _ _ _ q915 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q911
                                 have q917 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q913 (Oom.dot (Int.ofNat 1) q905 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q892) q916
                                 have q918 := Oom.fuse_cancel _ _ _ _ _ _ q57 q913 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q919 := Oom.fuse_both _ _ _ _ _ _ q918 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                 have q920 := Oom.fuse_pos _ _ _ _ _ _ q919 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q917)
                                 have q921 := Oom.fuse_left _ _ _ _ _ _ q53 q913 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 let q922 := Oom.L (tally fun (i : κ) => OfNat.ofNat (nat_lit 0))
                                 have q923 := Oom.fuse_cancel _ _ _ _ _ _ q921 q922 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q924 := Oom.fuse_both _ _ _ _ _ _ q923 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q925 := Oom.fuse_neg _ _ _ _ _ _ q924 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q920
                                 have q926 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q922 (Oom.dot (Int.ofNat 1) q913 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q891) q925
                                 have q927 := Oom.fuse_cancel _ _ _ _ _ _ q57 q922 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q928 := Oom.fuse_both _ _ _ _ _ _ q927 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q929 := Oom.fuse_pos _ _ _ _ _ _ q928 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q926)
                                 have q930 := Oom.FM.Forward.constImp (Oom.Miss false q733) _ q929
                                 have q931 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q731 (Oom.dot (Int.ofNat 1) q747 Oom.dotZ)))) _ _ (And.left q745) q889 q930
                                 let q933 := Oom.L q5
                                 let q934 := Oom.dot (Int.negSucc 0) q933 Oom.dotZ
                                 have q937 := Oom.fuse_right _ _ _ _ _ _ q230 q65 (Int.negSucc 2) (Int.ofNat 3) rfl
                                 have q938 := Oom.fuse_left _ _ _ _ _ _ q937 q933 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q939 := Oom.fuse_cancel _ _ _ _ _ _ q938 q731 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q940 := Oom.fuse_both _ _ _ _ _ _ q939 Oom.dotU (Int.ofNat 0) (Int.negSucc 143) (Int.ofNat 144) (@Eq.refl ℤ (Int.ofNat 144))
                                 let q942 := Oom.L q4
                                 let q943 := Oom.dot (Int.negSucc 0) q942 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)
                                 let q944 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q933 q943)
                                 let q947 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q942 Oom.dotZ)
                                 have q949 := fun (q941 : Oom.Miss false q944) (q945 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ))) (q946 : Oom.Miss false q947) =>
                                   Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q933 _ q943 _ (@Oom.Order.step _ _ _ q942 _ _ rfl) rfl) q941) q945 q946
                                 have q950 := Oom.fuse_left _ _ _ _ _ _ q937 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q951 := Oom.fuse_left _ _ _ _ _ _ q950 q942 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q952 := Oom.fuse_cancel _ _ _ _ _ _ q951 q933 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q953 := Oom.fuse_both _ _ _ _ _ _ q952 Oom.dotU (Int.ofNat 0) (Int.negSucc 143) (Int.ofNat 144) (@Eq.refl ℤ (Int.ofNat 144))
                                 have q954 := Oom.fuse_cancel _ _ _ _ _ _ q270 q65 (Int.ofNat 3) (Int.negSucc 2) rfl
                                 have q955 := Oom.fuse_left _ _ _ _ _ _ q954 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q956 := Oom.fuse_cancel _ _ _ _ _ _ q955 q942 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q957 := Oom.fuse_both _ _ _ _ _ _ q956 Oom.dotU (Int.ofNat 144) (Int.negSucc 63) (Int.ofNat 80) (@Eq.refl ℤ (Int.ofNat 80))
                                 have q958 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ shield 80))
                                 have q959 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 80)) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (shield_eq 80)))
                                 have q960 := Oom.fuse_cancel _ _ _ _ _ _ q57 (Oom.V (shield 80)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q961 := Oom.fuse_both _ _ _ _ _ _ q960 Oom.dotU (Int.ofNat 80) (Int.negSucc 79) (Int.ofNat 0) rfl
                                 have q962 := Oom.fuse_pos _ _ _ _ _ _ q961 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q959
                                 have q963 := Oom.fuse_left _ _ _ _ _ _ q53 (Oom.V (shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q964 := Oom.fuse_cancel _ _ _ _ _ _ q963 (Oom.L (2 ^ shield 80)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q965 := Oom.fuse_both _ _ _ _ _ _ q964 Oom.dotU (Int.ofNat 0) (Int.negSucc 79) (Int.ofNat 80) (@Eq.refl ℤ (Int.ofNat 80))
                                 have q966 := Oom.fuse_neg _ _ _ _ _ _ q965 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q962
                                 have q967 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) (Oom.dot (Int.negSucc 0) (Oom.V (shield 80)) Oom.dotZ)))) _ q958 q966
                                 have q968 := Oom.fuse_cancel _ _ _ _ _ _ q57 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q969 := Oom.fuse_both _ _ _ _ _ _ q968 Oom.dotU (Int.ofNat 80) (Int.negSucc 79) (Int.ofNat 0) rfl
                                 have q970 := Oom.fuse_pos _ _ _ _ _ _ q969 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q967)
                                 let q972 := q64 + q3
                                 let q973 := Oom.L (q108 * q972)
                                 let q974 := Oom.dot (Int.negSucc 0) q973 Oom.dotZ
                                 let q975 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q942 q974)
                                 have q977 := fun (q971 : Oom.Miss false q975) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ q4 rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q973 q942 _ q974 rfl) q971)
                                 let q979 := Oom.L q972
                                 let q980 := Oom.dot (Int.negSucc 0) q979 q147
                                 let q981 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q973 q980)
                                 let q984 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q979 Oom.dotZ)
                                 have q986 := fun (q978 : Oom.Miss false q981) (q982 : Oom.Miss false q148) (q983 : Oom.Miss false q984) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q973 _ q980 _
                                   (@Oom.Order.step _ _ q109 q979 _ q147 rfl) rfl) q978) q982 q983
                                 have q987 := Oom.fuse_left _ _ _ _ _ _ q937 q109 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q988 := Oom.fuse_left _ _ _ _ _ _ q987 q979 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q989 := Oom.fuse_cancel _ _ _ _ _ _ q988 q973 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q990 := Oom.fuse_both _ _ _ _ _ _ q989 Oom.dotU (Int.ofNat 0) (Int.negSucc 63) (Int.ofNat 64) (@Eq.refl ℤ (Int.ofNat 64))
                                 have q991 := Oom.fuse_both _ _ _ _ _ _ q236 q65 (Int.ofNat 3) (Int.negSucc 0) (Int.ofNat 2) rfl
                                 have q992 := Oom.fuse_left _ _ _ _ _ _ q991 q109 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q993 := Oom.fuse_cancel _ _ _ _ _ _ q992 q979 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q994 := Oom.fuse_both _ _ _ _ _ _ q993 Oom.dotU (Int.ofNat 64) (Int.ofNat 0) (Int.ofNat 64) (@Eq.refl ℤ (Int.ofNat 64))
                                 have q995 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q229 q275 q280 q288)
                                 have q996 := Oom.fuse_cancel _ _ _ _ _ _ q270 q65 (Int.ofNat 2) (Int.negSucc 1) rfl
                                 have q997 := Oom.fuse_cancel _ _ _ _ _ _ q996 q109 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q998 := Oom.fuse_both _ _ _ _ _ _ q997 Oom.dotU (Int.ofNat 64) (Int.negSucc 63) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q999 := Oom.fuse_pos _ _ _ _ _ _ q998 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q995
                                 have q1000 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q972))
                                 have q1001 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q979 q71)) q1000
                                 have q1002 := Oom.fuse_pos _ _ _ _ _ _ q994 rfl rfl rfl true _ q999 q1001
                                 have q1003 := Oom.fuse_neg _ _ _ _ _ _ q990 rfl rfl rfl false false q1002
                                 have q1004 := Oom.fuse_right _ _ _ _ _ _ q57 q65 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1005 := Oom.fuse_cancel _ _ _ _ _ _ q1004 q979 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1006 := Oom.fuse_both _ _ _ _ _ _ q1005 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q1007 := Oom.fuse_cancel _ _ _ _ _ _ q57 q65 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1008 := Oom.fuse_both _ _ _ _ _ _ q1007 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q1009 := Oom.fuse_pos _ _ _ _ _ _ q1008 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q104)
                                 have q1010 := Oom.fuse_pos _ _ _ _ _ _ q1006 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1009 q1001
                                 let q1011 := Oom.dot (Int.negSucc 63) Oom.dotU (Oom.dot (Int.ofNat 1) q973 q69)
                                 have q1012 := Oom.FM.Forward.constImp (Oom.Miss false q1011) _ q1010
                                 have q1013 := Oom.fuse_pos _ _ _ _ _ _ q95 rfl rfl rfl false _ q278 (Oom.FM.Forward.toHolds _ _ q104)
                                 have q1014 := Oom.fuse_pos _ _ _ _ _ _ q220 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1013 q995
                                 have q1015 := Oom.FM.Forward.constImp (Oom.Miss false q1011) _ q1014
                                 have q1016 := Oom.FM.Forward.lift3 _ _ _ _ q986 q1003 q1015 q1012
                                 have q1017 := Oom.fuse_cancel _ _ _ _ _ _ q954 q973 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1018 := Oom.fuse_both _ _ _ _ _ _ q1017 Oom.dotU (Int.ofNat 64) (Int.negSucc 63) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1019 := Oom.fuse_pos _ _ _ _ _ _ q1018 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1016)
                                 have q1020 := Oom.fuse_left _ _ _ _ _ _ q937 q973 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1021 := Oom.fuse_cancel _ _ _ _ _ _ q1020 q942 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1022 := Oom.fuse_both _ _ _ _ _ _ q1021 Oom.dotU (Int.ofNat 0) (Int.negSucc 63) (Int.ofNat 64) (@Eq.refl ℤ (Int.ofNat 64))
                                 have q1023 := Oom.fuse_neg _ _ _ _ _ _ q1022 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1019
                                 have q1024 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q977 q1023)
                                 have q1025 := Oom.fuse_pos _ _ _ _ _ _ q957 rfl rfl rfl true _ q970 q1024
                                 have q1026 := Oom.fuse_neg _ _ _ _ _ _ q953 rfl rfl rfl false false q1025
                                 have q1027 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 81)
                                 have q1028 := Oom.fuse_cancel _ _ _ _ _ _ q1027 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1029 := Oom.fuse_both _ _ _ _ _ _ q1028 Oom.dotU (Int.negSucc 0) (Int.negSucc 79) (Int.negSucc 0) rfl
                                 have q1030 := Oom.fuse_pos _ _ _ _ _ _ q1029 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q967)
                                 let q1031 := Oom.dot (Int.negSucc 143) Oom.dotU (Oom.dot (Int.ofNat 1) q933 q69)
                                 have q1032 := Oom.FM.Forward.constImp (Oom.Miss false q1031) _ q1030
                                 have q1033 := Oom.fuse_cancel _ _ _ _ _ _ q313 q942 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1034 := Oom.fuse_both _ _ _ _ _ _ q1033 Oom.dotU (Int.negSucc 0) (Int.negSucc 63) (Int.negSucc 64) rfl
                                 have q1035 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.negSucc 64) (Int.ofNat 0) (Int.negSucc 64) rfl
                                 have q1036 := Oom.fuse_pos _ _ _ _ _ _ q1035 rfl rfl rfl false _ q278 (Oom.FM.Forward.toHolds _ _ q104)
                                 have q1037 := Oom.fuse_pos _ _ _ _ _ _ q1034 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1036 q1024
                                 have q1038 := Oom.FM.Forward.constImp (Oom.Miss false q1031) _ q1037
                                 have q1039 := Oom.FM.Forward.lift3 _ _ _ _ q949 q1026 q1032 q1038
                                 have q1040 := Oom.fuse_cancel _ _ _ _ _ _ q954 q933 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1041 := Oom.fuse_both _ _ _ _ _ _ q1040 Oom.dotU (Int.ofNat 144) (Int.negSucc 143) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1042 := Oom.fuse_pos _ _ _ _ _ _ q1041 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1039)
                                 have q1043 := Oom.fuse_neg _ _ _ _ _ _ q940 rfl rfl rfl true true q1042
                                 have q1048 := fun (q1045 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q714 (Oom.dot (Int.ofNat 1) q698 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) Oom.dotZ)))))
                                   (q1046 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q714 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q21)) (@Oom.Order.restore _ _ _ _
                                   (@Oom.Order.ins _ q714 _ _ _ (@Oom.Order.step _ _ _ q698 _ _ rfl) rfl) q1045) q1046
                                 have q1053 := fun (q1050 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q675 (Oom.dot (Int.ofNat 1) q654 q678)))) (q1051 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q675 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q108 q653 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q675 _ _ _ (@Oom.Order.step _ _ q109 q654 _ q678 rfl) rfl) q1050) q1051
                                 have q1054 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q653))
                                 have q1056 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q19))
                                 have q1057 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q18))
                                 have q1063 := fun (q1060 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q519 (Oom.dot (Int.ofNat 1) q491 (Oom.dot (Int.ofNat 1) (Oom.L 128) Oom.dotZ))))) (q1061 : Oom.Miss false
                                   (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q519 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q16)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q519 _ _ _
                                   (@Oom.Order.step _ _ _ q491 _ _ rfl) rfl) q1060) q1061
                                 have q1078 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 46)
                                 have q1079 := Oom.fuse_cancel _ _ _ _ _ _ q1078 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1080 := Oom.fuse_both _ _ _ _ _ _ q1079 Oom.dotU (Int.ofNat 34) (Int.negSucc 79) (Int.negSucc 0) rfl
                                 have q1082 := Oom.fuse_left _ _ _ _ _ _ q57 q109 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1083 := Oom.fuse_left _ _ _ _ _ _ q1082 q338 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1084 := Oom.fuse_cancel _ _ _ _ _ _ q1083 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1085 := Oom.fuse_both _ _ _ _ _ _ q1084 Oom.dotU (Int.ofNat 31) (Int.negSucc 79) (Int.negSucc 48) rfl
                                 have q1088 := Oom.fuse_left _ _ _ _ _ _ q57 q65 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1089 := Oom.fuse_left _ _ _ _ _ _ q1088 q338 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1090 := Oom.fuse_cancel _ _ _ _ _ _ q1089 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1091 := Oom.fuse_both _ _ _ _ _ _ q1090 Oom.dotU (Int.ofNat 33) (Int.negSucc 79) (Int.negSucc 46) rfl
                                 have q1093 := Oom.fuse_left _ _ _ _ _ _ q57 q290 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1094 := Oom.fuse_left _ _ _ _ _ _ q1093 q338 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1095 := Oom.fuse_cancel _ _ _ _ _ _ q1094 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1096 := Oom.fuse_both _ _ _ _ _ _ q1095 Oom.dotU (Int.ofNat 43) (Int.negSucc 79) (Int.negSucc 36) rfl
                                 have q1099 := Oom.fuse_left _ _ _ _ _ _ q57 q338 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1100 := Oom.fuse_cancel _ _ _ _ _ _ q1099 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1101 := Oom.fuse_both _ _ _ _ _ _ q1100 Oom.dotU (Int.ofNat 34) (Int.negSucc 79) (Int.negSucc 45) rfl
                                 have q1103 := Oom.fuse_left _ _ _ _ _ _ q88 q338 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1104 := Oom.fuse_cancel _ _ _ _ _ _ q1103 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1105 := Oom.fuse_both _ _ _ _ _ _ q1104 Oom.dotU (Int.ofNat 43) (Int.negSucc 79) (Int.negSucc 36) rfl
                                 have q1109 := fun (q1067 : Oom.Miss false (Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ)) → False)
                                   (q1068 : Oom.Miss false q148 → Oom.Miss false q343 → Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q345 → Oom.Miss true
                                   (Oom.dot (Int.ofNat 31) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q344)) → Oom.Miss true (Oom.dot (Int.ofNat 33) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                   (2 ^ shield 80)) q346)) → Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q348)) → Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L (2 ^ shield 80)) q342)) → Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q349)) → False) (q1069 : Oom.Miss false q148) (q1070 : Oom.Miss false q343)
                                   (q1071 : Oom.Miss false q345) (q1072 : Oom.Miss true (Oom.dot (Int.negSucc 46) Oom.dotU q346)) (q1073 : Oom.Miss true (Oom.dot (Int.negSucc 36) Oom.dotU q348)) (q1074 : Oom.Miss true (Oom.dot
                                   (Int.negSucc 36) Oom.dotU q349)) => have q1076 := (fun (q1075 : Oom.Miss false (Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ))) => q1067 q1075 :);
                                   have q1086 := (Oom.weaken true false (Int.negSucc 48) (Int.negSucc 0) q344 rfl q1071 :); have q1098 := (Oom.weaken true false (Int.negSucc 45) (Int.negSucc 0) q342 rfl q1070 :); have q1108 := (fun
                                   (q1077 : Oom.Holds false (Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ))) => have q1081 := (Oom.fuse_pos _ _ _ _ _ _ q1080 (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1077 :); have q1087 := (Oom.fuse_pos _ _ _ _ _ _ q1085 rfl rfl rfl true _ q1086 q1077 :);
                                   have q1092 := (Oom.fuse_pos _ _ _ _ _ _ q1091 rfl rfl rfl true _ q1072 q1077 :); have q1097 := (Oom.fuse_pos _ _ _ _ _ _ q1096 rfl rfl rfl true _ q1073 q1077 :);
                                   have q1102 := (Oom.fuse_pos _ _ _ _ _ _ q1101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1098 q1077 :); have q1106 := (Oom.fuse_pos _ _ _ _ _ _ q1105 (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1074 q1077 :); (q1068 q1069 q1070 q1081 q1071 q1087 q1092 q1097 q1102 q1106 :) :); (Oom.pivot _ _ q1076 q1108 :)
                                 let q1111 := Oom.L q3
                                 let q1112 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1111 q342)
                                 let q1114 := Oom.dot (Int.negSucc 0) q1111 Oom.dotZ
                                 let q1115 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q147
                                 let q1116 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q66
                                 let q1117 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) (Oom.dot (Int.ofNat 1) q338 Oom.dotZ)
                                 let q1118 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q347
                                 have q1131 := Oom.fuse_right _ _ _ _ _ _ q57 q338 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1132 := Oom.fuse_cancel _ _ _ _ _ _ q1131 q1111 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1133 := Oom.fuse_both _ _ _ _ _ _ q1132 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q1135 := Oom.fuse_right _ _ _ _ _ _ q1082 q338 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1136 := Oom.fuse_cancel _ _ _ _ _ _ q1135 q1111 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1137 := Oom.fuse_both _ _ _ _ _ _ q1136 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q1139 := Oom.fuse_left _ _ _ _ _ _ q1135 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1140 := Oom.fuse_cancel _ _ _ _ _ _ q1139 q1111 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1141 := Oom.fuse_both _ _ _ _ _ _ q1140 Oom.dotU (Int.ofNat 31) (Int.ofNat 0) (Int.ofNat 31) (@Eq.refl ℤ (Int.ofNat 31))
                                 have q1143 := Oom.fuse_right _ _ _ _ _ _ q1088 q338 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1144 := Oom.fuse_left _ _ _ _ _ _ q1143 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1145 := Oom.fuse_cancel _ _ _ _ _ _ q1144 q1111 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1146 := Oom.fuse_both _ _ _ _ _ _ q1145 Oom.dotU (Int.ofNat 33) (Int.ofNat 0) (Int.ofNat 33) (@Eq.refl ℤ (Int.ofNat 33))
                                 have q1148 := Oom.fuse_cancel _ _ _ _ _ _ q57 q338 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1149 := Oom.fuse_left _ _ _ _ _ _ q1148 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1150 := Oom.fuse_cancel _ _ _ _ _ _ q1149 q1111 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1151 := Oom.fuse_both _ _ _ _ _ _ q1150 Oom.dotU (Int.ofNat 34) (Int.ofNat 0) (Int.ofNat 34) (@Eq.refl ℤ (Int.ofNat 34))
                                 have q1153 := Oom.fuse_right _ _ _ _ _ _ q1093 q338 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1154 := Oom.fuse_left _ _ _ _ _ _ q1153 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1155 := Oom.fuse_cancel _ _ _ _ _ _ q1154 q1111 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1156 := Oom.fuse_both _ _ _ _ _ _ q1155 Oom.dotU (Int.ofNat 43) (Int.ofNat 0) (Int.ofNat 43) (@Eq.refl ℤ (Int.ofNat 43))
                                 have q1158 := Oom.fuse_left _ _ _ _ _ _ q1131 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1159 := Oom.fuse_cancel _ _ _ _ _ _ q1158 q1111 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1160 := Oom.fuse_both _ _ _ _ _ _ q1159 Oom.dotU (Int.ofNat 34) (Int.ofNat 0) (Int.ofNat 34) (@Eq.refl ℤ (Int.ofNat 34))
                                 have q1162 := Oom.fuse_right _ _ _ _ _ _ q88 q338 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1163 := Oom.fuse_left _ _ _ _ _ _ q1162 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1164 := Oom.fuse_cancel _ _ _ _ _ _ q1163 q1111 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1165 := Oom.fuse_both _ _ _ _ _ _ q1164 Oom.dotU (Int.ofNat 43) (Int.ofNat 0) (Int.ofNat 43) (@Eq.refl ℤ (Int.ofNat 43))
                                 have q1170 := fun (q1110 : Oom.Miss false q1112 → False) (q1113 : Oom.Miss false q148 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1114) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1111 q147)) → Oom.Miss true (Oom.dot (Int.ofNat 31) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q1111 q1115)) → Oom.Miss true (Oom.dot (Int.ofNat 33) Oom.dotU (Oom.dot (Int.negSucc 0) q1111 q1116)) → Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q1111 q1117)) → Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) q1111 q1118)) → Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0) q1111
                                   (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) q1111 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) (Oom.dot
                                   (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) → False) (q1119 : Oom.Miss false q148) (q1120 : Oom.Miss false q343) (q1121 : Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                   (2 ^ shield 80)) Oom.dotZ))) (q1122 : Oom.Miss false q345) (q1123 : Oom.Miss true (Oom.dot (Int.ofNat 31) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q344))) (q1124 : Oom.Miss true (Oom.dot
                                   (Int.ofNat 33) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q346))) (q1125 : Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q348)))
                                   (q1126 : Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q342))) (q1127 : Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                   (2 ^ shield 80)) q349))) => have q1129 := (fun (q1128 : Oom.Miss false q1112) => q1110 q1128 :); have q1167 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 34) (Oom.dot (Int.negSucc 0) (Oom.L
                                   (2 ^ shield 80)) Oom.dotZ) rfl q1121 :); have q1169 := (fun (q1130 : Oom.Holds false q1112) => have q1134 := (Oom.fuse_pos _ _ _ _ _ _ q1133 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) false _ q1120 q1130 :); have q1138 := (Oom.fuse_pos _ _ _ _ _ _ q1137 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1122 q1130 :);
                                   have q1142 := (Oom.fuse_pos _ _ _ _ _ _ q1141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1123 q1130 :);
                                   have q1147 := (Oom.fuse_pos _ _ _ _ _ _ q1146 rfl rfl rfl true _ q1124 q1130 :); have q1152 := (Oom.fuse_pos _ _ _ _ _ _ q1151 rfl rfl rfl true _ q1121 q1130 :);
                                   have q1157 := (Oom.fuse_pos _ _ _ _ _ _ q1156 rfl rfl rfl true _ q1125 q1130 :); have q1161 := (Oom.fuse_pos _ _ _ _ _ _ q1160 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) true _ q1126 q1130 :); have q1166 := (Oom.fuse_pos _ _ _ _ _ _ q1165 rfl rfl rfl true _ q1127 q1130 :); (q1113 q1119 q1134 q1167 q1138 q1142 q1147 q1152 q1157 q1161 q1166 :) :);
                                   (Oom.pivot _ _ q1129 q1169 :)
                                 have q1171 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q3))
                                 let q1173 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q979 q1114)
                                 have q1188 := Oom.fuse_right _ _ _ _ _ _ q57 q1111 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1189 := Oom.fuse_cancel _ _ _ _ _ _ q1188 q979 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1190 := Oom.fuse_both _ _ _ _ _ _ q1189 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q1192 := Oom.fuse_right _ _ _ _ _ _ q1082 q1111 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1193 := Oom.fuse_cancel _ _ _ _ _ _ q1192 q979 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1194 := Oom.fuse_both _ _ _ _ _ _ q1193 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                 have q1196 := Oom.fuse_left _ _ _ _ _ _ q1082 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1197 := Oom.fuse_right _ _ _ _ _ _ q1196 q1111 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1198 := Oom.fuse_cancel _ _ _ _ _ _ q1197 q979 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1199 := Oom.fuse_both _ _ _ _ _ _ q1198 Oom.dotU (Int.ofNat 31) (Int.ofNat 0) (Int.ofNat 31) (@Eq.refl ℤ (Int.ofNat 31))
                                 have q1201 := Oom.fuse_left _ _ _ _ _ _ q1088 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1202 := Oom.fuse_right _ _ _ _ _ _ q1201 q1111 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1203 := Oom.fuse_cancel _ _ _ _ _ _ q1202 q979 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1204 := Oom.fuse_both _ _ _ _ _ _ q1203 Oom.dotU (Int.ofNat 33) (Int.ofNat 0) (Int.ofNat 33) (@Eq.refl ℤ (Int.ofNat 33))
                                 have q1206 := Oom.fuse_left _ _ _ _ _ _ q57 q338 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1207 := Oom.fuse_left _ _ _ _ _ _ q1206 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1208 := Oom.fuse_right _ _ _ _ _ _ q1207 q1111 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1209 := Oom.fuse_cancel _ _ _ _ _ _ q1208 q979 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1210 := Oom.fuse_both _ _ _ _ _ _ q1209 Oom.dotU (Int.ofNat 34) (Int.ofNat 0) (Int.ofNat 34) rfl
                                 have q1212 := Oom.fuse_left _ _ _ _ _ _ q1093 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1213 := Oom.fuse_right _ _ _ _ _ _ q1212 q1111 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1214 := Oom.fuse_cancel _ _ _ _ _ _ q1213 q979 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1215 := Oom.fuse_both _ _ _ _ _ _ q1214 Oom.dotU (Int.ofNat 43) (Int.ofNat 0) (Int.ofNat 43) (@Eq.refl ℤ (Int.ofNat 43))
                                 have q1217 := Oom.fuse_left _ _ _ _ _ _ q57 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1218 := Oom.fuse_right _ _ _ _ _ _ q1217 q1111 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1219 := Oom.fuse_cancel _ _ _ _ _ _ q1218 q979 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1220 := Oom.fuse_both _ _ _ _ _ _ q1219 Oom.dotU (Int.ofNat 34) (Int.ofNat 0) (Int.ofNat 34) (@Eq.refl ℤ (Int.ofNat 34))
                                 have q1222 := Oom.fuse_left _ _ _ _ _ _ q88 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1223 := Oom.fuse_right _ _ _ _ _ _ q1222 q1111 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1224 := Oom.fuse_cancel _ _ _ _ _ _ q1223 q979 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1225 := Oom.fuse_both _ _ _ _ _ _ q1224 Oom.dotU (Int.ofNat 43) (Int.ofNat 0) (Int.ofNat 43) (@Eq.refl ℤ (Int.ofNat 43))
                                 have q1229 := fun (q1172 : Oom.Miss false q1173 → False) (q1174 : Oom.Miss false q148 → Oom.Miss false q984 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                   (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q980) → Oom.Miss true (Oom.dot (Int.ofNat 31) Oom.dotU (Oom.dot (Int.negSucc 0) q979 q1115)) → Oom.Miss true (Oom.dot
                                   (Int.ofNat 33) Oom.dotU (Oom.dot (Int.negSucc 0) q979 q1116)) → Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0) q979 q1117)) → Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q979 q1118)) → Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0) q979 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ))) → Oom.Miss true (Oom.dot
                                   (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) q979 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) → False) (q1175 : Oom.Miss false q148)
                                   (q1176 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1114)) (q1177 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)))
                                   (q1178 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1111 q147))) (q1179 : Oom.Miss true (Oom.dot (Int.ofNat 31) Oom.dotU (Oom.dot (Int.negSucc 0) q1111 q1115)))
                                   (q1180 : Oom.Miss true (Oom.dot (Int.ofNat 33) Oom.dotU (Oom.dot (Int.negSucc 0) q1111 q1116))) (q1181 : Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0) q1111 q1117)))
                                   (q1182 : Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) q1111 q1118))) (q1183 : Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0) q1111 (Oom.dot
                                   (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)))) (q1184 : Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) q1111 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) (Oom.dot
                                   (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))) => have q1186 := (fun (q1185 : Oom.Miss false q1173) => q1172 q1185 :); have q1228 := (fun (q1187 : Oom.Holds false q1173) =>
                                   have q1191 := (Oom.fuse_pos _ _ _ _ _ _ q1190 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1176 q1187 :); have q1195 := (Oom.fuse_pos _ _ _ _ _ _ q1194 (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1178 q1187 :); have q1200 := (Oom.fuse_pos _ _ _ _ _ _ q1199 rfl rfl rfl true _ q1179 q1187 :);
                                   have q1205 := (Oom.fuse_pos _ _ _ _ _ _ q1204 rfl rfl rfl true _ q1180 q1187 :); have q1211 := (Oom.fuse_pos _ _ _ _ _ _ q1210 rfl rfl rfl true _ q1181 q1187 :);
                                   have q1216 := (Oom.fuse_pos _ _ _ _ _ _ q1215 rfl rfl rfl true _ q1182 q1187 :); have q1221 := (Oom.fuse_pos _ _ _ _ _ _ q1220 rfl rfl rfl true _ q1183 q1187 :);
                                   have q1226 := (Oom.fuse_pos _ _ _ _ _ _ q1225 rfl rfl rfl true _ q1184 q1187 :); (q1174 q1175 q1191 q1177 q1195 q1200 q1205 q1211 q1216 q1221 q1226 :) :); (Oom.pivot _ _ q1186 q1228 :)
                                 have q1230 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q972))
                                 let q1233 := Oom.dot (Int.ofNat 1) q109 q66
                                 let q1234 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q1233
                                 let q1235 := Oom.dot (Int.ofNat 1) q338 q678
                                 let q1236 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q1235
                                 let q1237 := Oom.dot (Int.ofNat 1) q290 q678
                                 let q1238 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q1237
                                 let q1239 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q678
                                 let q1240 := Oom.dot (Int.ofNat 1) q109 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                                 let q1241 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q1240
                                 have q1255 := Oom.fuse_right _ _ _ _ _ _ q57 q109 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1256 := Oom.fuse_right _ _ _ _ _ _ q1255 q979 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1257 := Oom.fuse_cancel _ _ _ _ _ _ q1256 q973 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1258 := Oom.fuse_both _ _ _ _ _ _ q1257 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q1260 := Oom.fuse_left _ _ _ _ _ _ q1255 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1261 := Oom.fuse_right _ _ _ _ _ _ q1260 q979 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1262 := Oom.fuse_cancel _ _ _ _ _ _ q1261 q973 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1263 := Oom.fuse_both _ _ _ _ _ _ q1262 Oom.dotU (Int.ofNat 31) (Int.ofNat 0) (Int.ofNat 31) (@Eq.refl ℤ (Int.ofNat 31))
                                 have q1265 := Oom.fuse_cancel _ _ _ _ _ _ q1088 q109 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1266 := Oom.fuse_left _ _ _ _ _ _ q1265 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1267 := Oom.fuse_right _ _ _ _ _ _ q1266 q979 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1268 := Oom.fuse_cancel _ _ _ _ _ _ q1267 q973 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1269 := Oom.fuse_both _ _ _ _ _ _ q1268 Oom.dotU (Int.ofNat 33) (Int.ofNat 0) (Int.ofNat 33) rfl
                                 have q1271 := Oom.fuse_cancel _ _ _ _ _ _ q57 q109 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1272 := Oom.fuse_left _ _ _ _ _ _ q1271 q338 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1273 := Oom.fuse_left _ _ _ _ _ _ q1272 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1274 := Oom.fuse_right _ _ _ _ _ _ q1273 q979 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1275 := Oom.fuse_cancel _ _ _ _ _ _ q1274 q973 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1276 := Oom.fuse_both _ _ _ _ _ _ q1275 Oom.dotU (Int.ofNat 34) (Int.ofNat 0) (Int.ofNat 34) rfl
                                 have q1278 := Oom.fuse_left _ _ _ _ _ _ q1271 q290 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1279 := Oom.fuse_left _ _ _ _ _ _ q1278 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1280 := Oom.fuse_right _ _ _ _ _ _ q1279 q979 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1281 := Oom.fuse_cancel _ _ _ _ _ _ q1280 q973 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1282 := Oom.fuse_both _ _ _ _ _ _ q1281 Oom.dotU (Int.ofNat 43) (Int.ofNat 0) (Int.ofNat 43) rfl
                                 have q1284 := Oom.fuse_left _ _ _ _ _ _ q1271 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1285 := Oom.fuse_right _ _ _ _ _ _ q1284 q979 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1286 := Oom.fuse_cancel _ _ _ _ _ _ q1285 q973 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1287 := Oom.fuse_both _ _ _ _ _ _ q1286 Oom.dotU (Int.ofNat 34) (Int.ofNat 0) (Int.ofNat 34) (@Eq.refl ℤ (Int.ofNat 34))
                                 have q1289 := Oom.fuse_cancel _ _ _ _ _ _ q88 q109 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1290 := Oom.fuse_left _ _ _ _ _ _ q1289 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1291 := Oom.fuse_right _ _ _ _ _ _ q1290 q979 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1292 := Oom.fuse_cancel _ _ _ _ _ _ q1291 q973 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1293 := Oom.fuse_both _ _ _ _ _ _ q1292 Oom.dotU (Int.ofNat 43) (Int.ofNat 0) (Int.ofNat 43) rfl
                                 have q1297 := fun (q1231 : Oom.Miss false q981 → Oom.Miss false q148 → Oom.Miss false q984 → False) (q1232 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                   (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q974) → Oom.Miss true (Oom.dot (Int.ofNat 31) Oom.dotU (Oom.dot (Int.negSucc 0) q973 (Oom.dot (Int.negSucc 0) (Oom.L
                                   (2 ^ shield 80)) Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 33) Oom.dotU (Oom.dot (Int.negSucc 0) q973 q1234)) → Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q973 q1236)) → Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) q973 q1238)) → Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q973 q1239)) → Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) q973 q1241)) → False) (q1242 : Oom.Miss false q148) (q1243 : Oom.Miss false q984)
                                   (q1244 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ))) (q1245 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q980))
                                   (q1246 : Oom.Miss true (Oom.dot (Int.ofNat 31) Oom.dotU (Oom.dot (Int.negSucc 0) q979 q1115))) (q1247 : Oom.Miss true (Oom.dot (Int.ofNat 33) Oom.dotU (Oom.dot (Int.negSucc 0) q979 q1116)))
                                   (q1248 : Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0) q979 q1117))) (q1249 : Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) q979 q1118)))
                                   (q1250 : Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0) q979 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)))) (q1251 : Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q979 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))))) => have q1253 := (fun (q1252 : Oom.Miss false q981) =>
                                   q1231 q1252 q1242 q1243 :); have q1296 := (fun (q1254 : Oom.Holds false q981) => have q1259 := (Oom.fuse_pos _ _ _ _ _ _ q1258 rfl rfl rfl false _ q1245 q1254 :);
                                   have q1264 := (Oom.fuse_pos _ _ _ _ _ _ q1263 rfl rfl rfl true _ q1246 q1254 :); have q1270 := (Oom.fuse_pos _ _ _ _ _ _ q1269 rfl rfl rfl true _ q1247 q1254 :);
                                   have q1277 := (Oom.fuse_pos _ _ _ _ _ _ q1276 rfl rfl rfl true _ q1248 q1254 :); have q1283 := (Oom.fuse_pos _ _ _ _ _ _ q1282 rfl rfl rfl true _ q1249 q1254 :);
                                   have q1288 := (Oom.fuse_pos _ _ _ _ _ _ q1287 rfl rfl rfl true _ q1250 q1254 :); have q1294 := (Oom.fuse_pos _ _ _ _ _ _ q1293 rfl rfl rfl true _ q1251 q1254 :);
                                   (q1232 q1244 q1259 q1264 q1270 q1277 q1283 q1288 q1294 :) :); (Oom.pivot _ _ q1253 q1296 :)
                                 have q1310 := Oom.fuse_right _ _ _ _ _ _ q57 q973 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1311 := Oom.fuse_cancel _ _ _ _ _ _ q1310 q942 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1312 := Oom.fuse_both _ _ _ _ _ _ q1311 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q1314 := Oom.fuse_right _ _ _ _ _ _ q1217 q973 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1315 := Oom.fuse_cancel _ _ _ _ _ _ q1314 q942 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1316 := Oom.fuse_both _ _ _ _ _ _ q1315 Oom.dotU (Int.ofNat 31) (Int.ofNat 0) (Int.ofNat 31) (@Eq.refl ℤ (Int.ofNat 31))
                                 have q1318 := Oom.fuse_left _ _ _ _ _ _ q1088 q109 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1319 := Oom.fuse_left _ _ _ _ _ _ q1318 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1320 := Oom.fuse_right _ _ _ _ _ _ q1319 q973 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1321 := Oom.fuse_cancel _ _ _ _ _ _ q1320 q942 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1322 := Oom.fuse_both _ _ _ _ _ _ q1321 Oom.dotU (Int.ofNat 33) (Int.ofNat 0) (Int.ofNat 33) rfl
                                 have q1324 := Oom.fuse_left _ _ _ _ _ _ q57 q109 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1325 := Oom.fuse_left _ _ _ _ _ _ q1324 q338 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1326 := Oom.fuse_left _ _ _ _ _ _ q1325 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1327 := Oom.fuse_right _ _ _ _ _ _ q1326 q973 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1328 := Oom.fuse_cancel _ _ _ _ _ _ q1327 q942 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1329 := Oom.fuse_both _ _ _ _ _ _ q1328 Oom.dotU (Int.ofNat 34) (Int.ofNat 0) (Int.ofNat 34) rfl
                                 have q1331 := Oom.fuse_left _ _ _ _ _ _ q1324 q290 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1332 := Oom.fuse_left _ _ _ _ _ _ q1331 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1333 := Oom.fuse_right _ _ _ _ _ _ q1332 q973 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1334 := Oom.fuse_cancel _ _ _ _ _ _ q1333 q942 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1335 := Oom.fuse_both _ _ _ _ _ _ q1334 Oom.dotU (Int.ofNat 43) (Int.ofNat 0) (Int.ofNat 43) rfl
                                 have q1337 := Oom.fuse_left _ _ _ _ _ _ q1324 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1338 := Oom.fuse_right _ _ _ _ _ _ q1337 q973 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1339 := Oom.fuse_cancel _ _ _ _ _ _ q1338 q942 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1340 := Oom.fuse_both _ _ _ _ _ _ q1339 Oom.dotU (Int.ofNat 34) (Int.ofNat 0) (Int.ofNat 34) (@Eq.refl ℤ (Int.ofNat 34))
                                 have q1342 := Oom.fuse_left _ _ _ _ _ _ q88 q109 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1343 := Oom.fuse_left _ _ _ _ _ _ q1342 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1344 := Oom.fuse_right _ _ _ _ _ _ q1343 q973 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1345 := Oom.fuse_cancel _ _ _ _ _ _ q1344 q942 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1346 := Oom.fuse_both _ _ _ _ _ _ q1345 Oom.dotU (Int.ofNat 43) (Int.ofNat 0) (Int.ofNat 43) rfl
                                 have q1351 := fun (q1298 : Oom.Miss false q975 → False) (q1299 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                   (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q947 → Oom.Miss true (Oom.dot (Int.ofNat 31) Oom.dotU q943) → Oom.Miss true (Oom.dot (Int.ofNat 33) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q942 q1234)) → Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0) q942 q1236)) → Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q942 q1238)) → Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0) q942 q1239)) → Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q942 q1241)) → False) (q1300 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ))) (q1301 : Oom.Miss false (Oom.dot
                                   (Int.negSucc 0) Oom.dotU q974)) (q1302 : Oom.Miss true (Oom.dot (Int.ofNat 31) Oom.dotU (Oom.dot (Int.negSucc 0) q973 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)))) (q1303 : Oom.Miss true
                                   (Oom.dot (Int.ofNat 33) Oom.dotU (Oom.dot (Int.negSucc 0) q973 q1234))) (q1304 : Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0) q973 q1236))) (q1305 : Oom.Miss true (Oom.dot
                                   (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) q973 q1238))) (q1306 : Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0) q973 q1239))) (q1307 : Oom.Miss true (Oom.dot
                                   (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) q973 q1241))) => have q1349 := (fun (q1309 : Oom.Holds false q975) => have q1313 := (Oom.fuse_pos _ _ _ _ _ _ q1312 (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1301 q1309 :); have q1317 := (Oom.fuse_pos _ _ _ _ _ _ q1316 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1302 q1309 :);
                                   have q1323 := (Oom.fuse_pos _ _ _ _ _ _ q1322 rfl rfl rfl true _ q1303 q1309 :); have q1330 := (Oom.fuse_pos _ _ _ _ _ _ q1329 rfl rfl rfl true _ q1304 q1309 :);
                                   have q1336 := (Oom.fuse_pos _ _ _ _ _ _ q1335 rfl rfl rfl true _ q1305 q1309 :); have q1341 := (Oom.fuse_pos _ _ _ _ _ _ q1340 rfl rfl rfl true _ q1306 q1309 :);
                                   have q1347 := (Oom.fuse_pos _ _ _ _ _ _ q1346 rfl rfl rfl true _ q1307 q1309 :); (q1299 q1300 q1313 q1317 q1323 q1330 q1336 q1341 q1347 :) :);
                                   (Oom.pivot _ _ (fun (q1308 : Oom.Miss false q975) => q1298 q1308) q1349 :)
                                 let q1354 := Oom.dot (Int.negSucc 0) q933 q1233
                                 let q1355 := Oom.dot (Int.negSucc 0) q933 q1235
                                 let q1356 := Oom.dot (Int.negSucc 0) q933 q1237
                                 let q1357 := Oom.dot (Int.negSucc 0) q933 q678
                                 let q1358 := Oom.dot (Int.negSucc 0) q933 q1240
                                 have q1370 := Oom.fuse_right _ _ _ _ _ _ q57 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1371 := Oom.fuse_right _ _ _ _ _ _ q1370 q942 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1372 := Oom.fuse_cancel _ _ _ _ _ _ q1371 q933 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1373 := Oom.fuse_both _ _ _ _ _ _ q1372 Oom.dotU (Int.ofNat 31) (Int.ofNat 0) (Int.ofNat 31) rfl
                                 have q1375 := Oom.fuse_right _ _ _ _ _ _ q1318 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1376 := Oom.fuse_right _ _ _ _ _ _ q1375 q942 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1377 := Oom.fuse_cancel _ _ _ _ _ _ q1376 q933 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1378 := Oom.fuse_both _ _ _ _ _ _ q1377 Oom.dotU (Int.ofNat 33) (Int.ofNat 0) (Int.ofNat 33) (@Eq.refl ℤ (Int.ofNat 33))
                                 have q1380 := Oom.fuse_right _ _ _ _ _ _ q1325 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1381 := Oom.fuse_right _ _ _ _ _ _ q1380 q942 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1382 := Oom.fuse_cancel _ _ _ _ _ _ q1381 q933 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1383 := Oom.fuse_both _ _ _ _ _ _ q1382 Oom.dotU (Int.ofNat 34) (Int.ofNat 0) (Int.ofNat 34) (@Eq.refl ℤ (Int.ofNat 34))
                                 have q1385 := Oom.fuse_right _ _ _ _ _ _ q1331 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1386 := Oom.fuse_right _ _ _ _ _ _ q1385 q942 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1387 := Oom.fuse_cancel _ _ _ _ _ _ q1386 q933 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1388 := Oom.fuse_both _ _ _ _ _ _ q1387 Oom.dotU (Int.ofNat 43) (Int.ofNat 0) (Int.ofNat 43) (@Eq.refl ℤ (Int.ofNat 43))
                                 have q1390 := Oom.fuse_right _ _ _ _ _ _ q1324 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1391 := Oom.fuse_right _ _ _ _ _ _ q1390 q942 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1392 := Oom.fuse_cancel _ _ _ _ _ _ q1391 q933 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1393 := Oom.fuse_both _ _ _ _ _ _ q1392 Oom.dotU (Int.ofNat 34) (Int.ofNat 0) (Int.ofNat 34) (@Eq.refl ℤ (Int.ofNat 34))
                                 have q1395 := Oom.fuse_right _ _ _ _ _ _ q1342 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1396 := Oom.fuse_right _ _ _ _ _ _ q1395 q942 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1397 := Oom.fuse_cancel _ _ _ _ _ _ q1396 q933 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1398 := Oom.fuse_both _ _ _ _ _ _ q1397 Oom.dotU (Int.ofNat 43) (Int.ofNat 0) (Int.ofNat 43) (@Eq.refl ℤ (Int.ofNat 43))
                                 have q1401 := fun (q1352 : Oom.Miss false q944 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q947 → False)
                                   (q1353 : Oom.Miss true (Oom.dot (Int.ofNat 31) Oom.dotU q934) → Oom.Miss true (Oom.dot (Int.ofNat 33) Oom.dotU q1354) → Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU q1355) → Oom.Miss true (Oom.dot
                                   (Int.ofNat 43) Oom.dotU q1356) → Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU q1357) → Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU q1358) → False) (q1359 : Oom.Miss false (Oom.dot
                                   (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ))) (q1360 : Oom.Miss false q947) (q1361 : Oom.Miss true (Oom.dot (Int.ofNat 31) Oom.dotU q943)) (q1362 : Oom.Miss true
                                   (Oom.dot (Int.ofNat 33) Oom.dotU (Oom.dot (Int.negSucc 0) q942 q1234))) (q1363 : Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0) q942 q1236))) (q1364 : Oom.Miss true (Oom.dot
                                   (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) q942 q1238))) (q1365 : Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0) q942 q1239))) (q1366 : Oom.Miss true (Oom.dot
                                   (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) q942 q1241))) => have q1368 := (fun (q1367 : Oom.Miss false q944) => q1352 q1367 q1359 q1360 :); have q1400 := (fun (q1369 : Oom.Holds false q944) =>
                                   have q1374 := (Oom.fuse_pos _ _ _ _ _ _ q1373 rfl rfl rfl true _ q1361 q1369 :); have q1379 := (Oom.fuse_pos _ _ _ _ _ _ q1378 rfl rfl rfl true _ q1362 q1369 :);
                                   have q1384 := (Oom.fuse_pos _ _ _ _ _ _ q1383 rfl rfl rfl true _ q1363 q1369 :); have q1389 := (Oom.fuse_pos _ _ _ _ _ _ q1388 rfl rfl rfl true _ q1364 q1369 :);
                                   have q1394 := (Oom.fuse_pos _ _ _ _ _ _ q1393 rfl rfl rfl true _ q1365 q1369 :); have q1399 := (Oom.fuse_pos _ _ _ _ _ _ q1398 rfl rfl rfl true _ q1366 q1369 :);
                                   (q1353 q1374 q1379 q1384 q1389 q1394 q1399 :) :); (Oom.pivot _ _ q1368 q1400 :)
                                 let q1404 := Oom.dot (Int.negSucc 0) Oom.dotU q934
                                 let q1405 := Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) q934
                                 let q1406 := Oom.dot (Int.negSucc 0) Oom.dotU q1405
                                 let q1407 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) q1354)
                                 let q1408 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) q1355)
                                 let q1409 := Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) q1356
                                 let q1410 := Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) q1357
                                 let q1411 := Oom.dot (Int.ofNat 2) Oom.dotU q1410
                                 let q1412 := Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 32)) q1358
                                 have q1423 := Oom.fuse_left _ _ _ _ _ _ q57 q933 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1424 := Oom.fuse_cancel _ _ _ _ _ _ q1423 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1425 := Oom.fuse_both _ _ _ _ _ _ q1424 Oom.dotU (Int.negSucc 0) (Int.ofNat 32) (Int.ofNat 31) rfl
                                 have q1427 := Oom.fuse_left _ _ _ _ _ _ q1318 q933 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1428 := Oom.fuse_cancel _ _ _ _ _ _ q1427 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1429 := Oom.fuse_both _ _ _ _ _ _ q1428 Oom.dotU (Int.ofNat 1) (Int.ofNat 32) (Int.ofNat 33) rfl
                                 have q1431 := Oom.fuse_left _ _ _ _ _ _ q1325 q933 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1432 := Oom.fuse_cancel _ _ _ _ _ _ q1431 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1433 := Oom.fuse_both _ _ _ _ _ _ q1432 Oom.dotU (Int.ofNat 2) (Int.ofNat 32) (Int.ofNat 34) rfl
                                 have q1435 := Oom.fuse_left _ _ _ _ _ _ q1331 q933 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1436 := Oom.fuse_cancel _ _ _ _ _ _ q1435 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1437 := Oom.fuse_both _ _ _ _ _ _ q1436 Oom.dotU (Int.ofNat 11) (Int.ofNat 32) (Int.ofNat 43) rfl
                                 have q1439 := Oom.fuse_left _ _ _ _ _ _ q1324 q933 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1440 := Oom.fuse_cancel _ _ _ _ _ _ q1439 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1441 := Oom.fuse_both _ _ _ _ _ _ q1440 Oom.dotU (Int.ofNat 2) (Int.ofNat 32) (Int.ofNat 34) rfl
                                 have q1443 := Oom.fuse_left _ _ _ _ _ _ q1342 q933 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1444 := Oom.fuse_cancel _ _ _ _ _ _ q1443 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1445 := Oom.fuse_both _ _ _ _ _ _ q1444 Oom.dotU (Int.ofNat 11) (Int.ofNat 32) (Int.ofNat 43) rfl
                                 have q1448 := fun (q1402 : Oom.Miss false (Oom.dot (Int.ofNat 32) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ)) → False)
                                   (q1403 : Oom.Miss true q1404 → Oom.Miss true q1406 → Oom.Miss true q1407 → Oom.Miss true q1408 → Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU q1409) → Oom.Miss true q1411 → Oom.Miss true (Oom.dot
                                   (Int.ofNat 11) Oom.dotU q1412) → False) (q1413 : Oom.Miss true (Oom.dot (Int.ofNat 31) Oom.dotU q934)) (q1414 : Oom.Miss true (Oom.dot (Int.ofNat 33) Oom.dotU q1354)) (q1415 : Oom.Miss true (Oom.dot
                                   (Int.ofNat 34) Oom.dotU q1355)) (q1416 : Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU q1356)) (q1417 : Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU q1357)) (q1418 : Oom.Miss true (Oom.dot
                                   (Int.ofNat 43) Oom.dotU q1358)) => have q1420 := (fun (q1419 : Oom.Miss false (Oom.dot (Int.ofNat 32) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 32)) Oom.dotZ))) => q1402 q1419 :);
                                   have q1422 := (Oom.weaken true true (Int.negSucc 0) (Int.ofNat 31) q934 rfl q1413 :); have q1447 := (fun (q1421 : Oom.Holds false (Oom.dot (Int.ofNat 32) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                   (2 ^ shield 32)) Oom.dotZ))) => have q1426 := (Oom.fuse_pos _ _ _ _ _ _ q1425 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1413 q1421 :);
                                   have q1430 := (Oom.fuse_pos _ _ _ _ _ _ q1429 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1414 q1421 :); have q1434 := (Oom.fuse_pos _ _ _ _ _ _ q1433 (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1415 q1421 :); have q1438 := (Oom.fuse_pos _ _ _ _ _ _ q1437 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1416 q1421 :);
                                   have q1442 := (Oom.fuse_pos _ _ _ _ _ _ q1441 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1417 q1421 :); have q1446 := (Oom.fuse_pos _ _ _ _ _ _ q1445 (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1418 q1421 :); (q1403 q1422 q1426 q1430 q1434 q1438 q1442 q1446 :) :); (Oom.pivot _ _ q1420 q1447 :)
                                 let q1451 := Oom.dot (Int.ofNat 3) Oom.dotU q1409
                                 let q1452 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 128) q1412)
                                 have q1464 := Oom.fuse_left _ _ _ _ _ _ q1443 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1465 := Oom.fuse_cancel _ _ _ _ _ _ q1464 (Oom.L 128) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1466 := Oom.fuse_both _ _ _ _ _ _ q1465 Oom.dotU (Int.ofNat 4) (Int.ofNat 7) (Int.ofNat 11) rfl
                                 have q1468 := Oom.fuse_left _ _ _ _ _ _ q1435 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1469 := Oom.fuse_cancel _ _ _ _ _ _ q1468 (Oom.L 128) (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1470 := Oom.fuse_both _ _ _ _ _ _ q1469 Oom.dotU (Int.ofNat 4) (Int.ofNat 7) (Int.ofNat 11) rfl
                                 have q1474 := fun (q1449 : Oom.Miss false (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 128) Oom.dotZ)) → False)
                                   (q1450 : Oom.Miss true q1404 → Oom.Miss true q1406 → Oom.Miss true q1407 → Oom.Miss true q1408 → Oom.Miss true q1451 → Oom.Miss true q1411 → Oom.Miss true q1452 → Oom.Miss true (Oom.dot
                                   (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 128) q1409)) → False) (q1453 : Oom.Miss true q1404) (q1454 : Oom.Miss true q1406) (q1455 : Oom.Miss true q1407) (q1456 : Oom.Miss true q1408)
                                   (q1457 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU q1409)) (q1458 : Oom.Miss true q1411) (q1459 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU q1412)) => have q1461 := (fun (q1460 : Oom.Miss false
                                   (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 128) Oom.dotZ))) => q1449 q1460 :); have q1463 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 11) q1409 rfl q1457 :); have q1473 := (fun
                                   (q1462 : Oom.Holds false (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 128) Oom.dotZ))) => have q1467 := (Oom.fuse_pos _ _ _ _ _ _ q1466 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) true _ q1459 q1462 :); have q1471 := (Oom.fuse_pos _ _ _ _ _ _ q1470 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1457 q1462 :);
                                   (q1450 q1453 q1454 q1455 q1456 q1463 q1458 q1467 q1471 :) :); (Oom.pivot _ _ q1461 q1473 :)
                                 let q1477 := Oom.dot (Int.ofNat 1) (Oom.L 128) q1410
                                 have q1488 := Oom.fuse_right _ _ _ _ _ _ q1324 q290 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1489 := Oom.fuse_left _ _ _ _ _ _ q1488 q933 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1490 := Oom.fuse_left _ _ _ _ _ _ q1489 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1491 := Oom.fuse_left _ _ _ _ _ _ q1490 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1492 := Oom.fuse_cancel _ _ _ _ _ _ q1491 q467 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1493 := Oom.fuse_both _ _ _ _ _ _ q1492 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
                                 have q1498 := fun (q1475 : Oom.Miss false q468 → False)
                                   (q1476 : Oom.Miss true q1404 → Oom.Miss true q1406 → Oom.Miss true q1407 → Oom.Miss true q1408 → Oom.Miss true q1451 → Oom.Miss true q1411 → Oom.Miss true q1452 → Oom.Miss true (Oom.dot
                                   (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q467 q1477)) → False) (q1478 : Oom.Miss true q1404) (q1479 : Oom.Miss true q1406) (q1480 : Oom.Miss true q1407) (q1481 : Oom.Miss true q1408)
                                   (q1482 : Oom.Miss true q1451) (q1483 : Oom.Miss true q1411) (q1484 : Oom.Miss true q1452) (q1485 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 128) q1409))) =>
                                   have q1496 := (fun (q1487 : Oom.Holds false q468) => have q1494 := (Oom.fuse_pos _ _ _ _ _ _ q1493 rfl rfl rfl true _ q1485 q1487 :); (q1476 q1478 q1479 q1480 q1481 q1482 q1483 q1484 q1494 :) :);
                                   (Oom.pivot _ _ (fun (q1486 : Oom.Miss false q468) => q1475 q1486) q1496 :)
                                 let q1500 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q491 q1477)
                                 have q1513 := Oom.fuse_right _ _ _ _ _ _ q88 q109 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1514 := Oom.fuse_right _ _ _ _ _ _ q1513 q933 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1515 := Oom.fuse_right _ _ _ _ _ _ q1514 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1516 := Oom.fuse_right _ _ _ _ _ _ q1515 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1517 := Oom.fuse_cancel _ _ _ _ _ _ q1516 q491 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1518 := Oom.fuse_both _ _ _ _ _ _ q1517 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) rfl
                                 have q1520 := Oom.fuse_right _ _ _ _ _ _ q57 q109 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1521 := Oom.fuse_right _ _ _ _ _ _ q1520 q933 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1522 := Oom.fuse_right _ _ _ _ _ _ q1521 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1523 := Oom.fuse_right _ _ _ _ _ _ q1522 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1524 := Oom.fuse_left _ _ _ _ _ _ q1523 q467 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1525 := Oom.fuse_cancel _ _ _ _ _ _ q1524 q491 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1526 := Oom.fuse_both _ _ _ _ _ _ q1525 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) rfl
                                 have q1529 := fun (q1499 : Oom.Miss true q1404 → Oom.Miss true q1406 → Oom.Miss true q1407 → Oom.Miss true q1408 → Oom.Miss true q1451 → Oom.Miss true q1500 → Oom.Miss true q1411 → False)
                                   (q1501 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q491 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q491 (Oom.dot (Int.ofNat 1) q467 Oom.dotZ))) → False) (q1502 : Oom.Miss true q1404) (q1503 : Oom.Miss true q1406) (q1504 : Oom.Miss true q1407) (q1505 : Oom.Miss true q1408)
                                   (q1506 : Oom.Miss true q1451) (q1507 : Oom.Miss true q1411) (q1508 : Oom.Miss true q1452) (q1509 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q467 q1477))) => have q1511 := (fun
                                   (q1510 : Oom.Miss true q1500) => q1499 q1502 q1503 q1504 q1505 q1506 q1510 q1507 :); have q1528 := (fun (q1512 : Oom.Holds true q1500) =>
                                   have q1519 := (Oom.fuse_pos _ _ _ _ _ _ q1518 rfl rfl rfl false _ q1508 q1512 :); have q1527 := (Oom.fuse_pos _ _ _ _ _ _ q1526 rfl rfl rfl false _ q1509 q1512 :); (q1501 q1519 q1527 :) :);
                                   (Oom.pivot _ _ q1511 q1528 :)
                                 let q1531 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q519 q1410)
                                 have q1543 := Oom.fuse_left _ _ _ _ _ _ q1522 (Oom.L 128) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1544 := Oom.fuse_left _ _ _ _ _ _ q1543 q491 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1545 := Oom.fuse_cancel _ _ _ _ _ _ q1544 q519 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1546 := Oom.fuse_both _ _ _ _ _ _ q1545 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                 have q1550 := fun (q1530 : Oom.Miss true q1404 → Oom.Miss true q1406 → Oom.Miss true q1407 → Oom.Miss true q1408 → Oom.Miss true q1531 → Oom.Miss true q1451 → False) (q1532 : Oom.Miss false (Oom.dot
                                   (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q519 (Oom.dot (Int.ofNat 1) q491 (Oom.dot (Int.ofNat 1) (Oom.L 128) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q519 Oom.dotZ)) → False) (q1533 : Oom.Miss true q1404) (q1534 : Oom.Miss true q1406) (q1535 : Oom.Miss true q1407) (q1536 : Oom.Miss true q1408) (q1537 : Oom.Miss true q1451)
                                   (q1538 : Oom.Miss true q1500) (q1539 : Oom.Miss true q1411) => have q1541 := (fun (q1540 : Oom.Miss true q1531) => q1530 q1533 q1534 q1535 q1536 q1540 q1537 :); have q1549 := (fun
                                   (q1542 : Oom.Holds true q1531) => have q1547 := (Oom.fuse_pos _ _ _ _ _ _ q1546 rfl rfl rfl false _ q1538 q1542 :); (q1532 q1547 (@Oom.fuse_pos _ _ _ _ q1531 q1411 (@Oom.fuse_both _ _ _ _ _ q1410
                                   (@Oom.fuse_cancel _ _ _ _ q1410 q1410 q1522 q519 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1539 q1542) :) :);
                                   (Oom.pivot _ _ q1541 q1549 :)
                                 let q1553 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q541 q1410)
                                 have q1562 := Oom.fuse_left _ _ _ _ _ _ q1439 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1563 := Oom.fuse_right _ _ _ _ _ _ q1562 q519 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1564 := Oom.fuse_cancel _ _ _ _ _ _ q1563 q541 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1565 := Oom.fuse_both _ _ _ _ _ _ q1564 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                 have q1569 := fun (q1551 : Oom.Miss false q542 → False) (q1552 : Oom.Miss true q1404 → Oom.Miss true q1406 → Oom.Miss true q1407 → Oom.Miss true q1408 → Oom.Miss true q1553 → Oom.Miss true q1451 → False)
                                   (q1554 : Oom.Miss true q1404) (q1555 : Oom.Miss true q1406) (q1556 : Oom.Miss true q1407) (q1557 : Oom.Miss true q1408) (q1558 : Oom.Miss true q1531) (q1559 : Oom.Miss true q1451) => have q1567 := (fun
                                   (q1561 : Oom.Holds false q542) => have q1566 := (Oom.fuse_pos _ _ _ _ _ _ q1565 rfl rfl rfl true _ q1558 q1561 :); (q1552 q1554 q1555 q1556 q1557 q1566 q1559 :) :);
                                   (Oom.pivot _ _ (fun (q1560 : Oom.Miss false q542) => q1551 q1560) q1567 :)
                                 have q1583 := fun (q1570 : Oom.Miss false q581 → False) (q1571 : Oom.Miss true q1404 → Oom.Miss true q1406 → Oom.Miss true q1407 → Oom.Miss true q1408 → Oom.Miss true q1553 → Oom.Miss true (Oom.dot
                                   (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q580 q1410)) → False) (q1572 : Oom.Miss true q1404) (q1573 : Oom.Miss true q1406) (q1574 : Oom.Miss true q1407) (q1575 : Oom.Miss true q1408)
                                   (q1576 : Oom.Miss true q1553) (q1577 : Oom.Miss true q1451) => have q1581 := (fun (q1579 : Oom.Holds false q581) => q1571 q1572 q1573 q1574 q1575 q1576 (@Oom.fuse_pos _ _ _ _ q581 q1451
                                   (@Oom.fuse_both _ _ _ _ _ q1409 (@Oom.fuse_cancel _ _ _ q1410 q347 q1409 q1490 q580 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) _ _ q1577 q1579) :); (Oom.pivot _ _ (fun (q1578 : Oom.Miss false q581) => q1570 q1578) q1581 :)
                                 let q1585 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q607 q1410)
                                 have q1596 := Oom.fuse_left _ _ _ _ _ _ q1522 q541 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1597 := Oom.fuse_cancel _ _ _ _ _ _ q1596 q607 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1598 := Oom.fuse_both _ _ _ _ _ _ q1597 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                 have q1600 := Oom.fuse_left _ _ _ _ _ _ q1522 q580 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1601 := Oom.fuse_cancel _ _ _ _ _ _ q1600 q607 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1602 := Oom.fuse_both _ _ _ _ _ _ q1601 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                 have q1605 := fun (q1584 : Oom.Miss true q1404 → Oom.Miss true q1406 → Oom.Miss true q1407 → Oom.Miss true q1585 → Oom.Miss true q1408 → False) (q1586 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
                                   (Oom.dot (Int.negSucc 0) q607 (Oom.dot (Int.ofNat 1) q541 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q607 (Oom.dot (Int.ofNat 1) q580 Oom.dotZ))) → False)
                                   (q1587 : Oom.Miss true q1404) (q1588 : Oom.Miss true q1406) (q1589 : Oom.Miss true q1407) (q1590 : Oom.Miss true q1408) (q1591 : Oom.Miss true q1553) (q1592 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU
                                   (Oom.dot (Int.ofNat 1) q580 q1410))) => have q1594 := (fun (q1593 : Oom.Miss true q1585) => q1584 q1587 q1588 q1589 q1593 q1590 :); have q1604 := (fun (q1595 : Oom.Holds true q1585) =>
                                   have q1599 := (Oom.fuse_pos _ _ _ _ _ _ q1598 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1591 q1595 :); have q1603 := (Oom.fuse_pos _ _ _ _ _ _ q1602 (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1592 q1595 :); (q1586 q1599 q1603 :) :); (Oom.pivot _ _ q1594 q1604 :)
                                 let q1607 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q630 q1410)
                                 have q1617 := Oom.fuse_left _ _ _ _ _ _ q1522 q607 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1618 := Oom.fuse_cancel _ _ _ _ _ _ q1617 q630 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1619 := Oom.fuse_both _ _ _ _ _ _ q1618 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                 have q1621 := Oom.fuse_left _ _ _ _ _ _ q1520 q338 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1622 := Oom.fuse_right _ _ _ _ _ _ q1621 q933 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1623 := Oom.fuse_right _ _ _ _ _ _ q1622 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1624 := Oom.fuse_cancel _ _ _ _ _ _ q1623 q630 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1625 := Oom.fuse_both _ _ _ _ _ _ q1624 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
                                 have q1628 := fun (q1606 : Oom.Miss true q1404 → Oom.Miss true q1406 → Oom.Miss true q1407 → Oom.Miss true q1607 → False) (q1608 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q630
                                   (Oom.dot (Int.ofNat 1) q607 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q630 (Oom.dot (Int.ofNat 1) q338 Oom.dotZ))) → False) (q1609 : Oom.Miss true q1404)
                                   (q1610 : Oom.Miss true q1406) (q1611 : Oom.Miss true q1407) (q1612 : Oom.Miss true q1585) (q1613 : Oom.Miss true q1408) => have q1615 := (fun (q1614 : Oom.Miss true q1607) =>
                                   q1606 q1609 q1610 q1611 q1614 :); have q1627 := (fun (q1616 : Oom.Holds true q1607) => have q1620 := (Oom.fuse_pos _ _ _ _ _ _ q1619 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) false _ q1612 q1616 :); have q1626 := (Oom.fuse_pos _ _ _ _ _ _ q1625 rfl rfl rfl false _ q1613 q1616 :); (q1608 q1620 q1626 :) :); (Oom.pivot _ _ q1615 q1627 :)
                                 let q1630 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q654 q1410)
                                 have q1639 := Oom.fuse_right _ _ _ _ _ _ q1088 q109 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1640 := Oom.fuse_right _ _ _ _ _ _ q1639 q933 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1641 := Oom.fuse_right _ _ _ _ _ _ q1640 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1642 := Oom.fuse_cancel _ _ _ _ _ _ q1641 q654 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1643 := Oom.fuse_both _ _ _ _ _ _ q1642 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                                 have q1645 := Oom.fuse_left _ _ _ _ _ _ q1522 q630 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1646 := Oom.fuse_cancel _ _ _ _ _ _ q1645 q654 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1647 := Oom.fuse_both _ _ _ _ _ _ q1646 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                 have q1650 := fun (q1629 : Oom.Miss true q1404 → Oom.Miss true q1630 → Oom.Miss true q1406 → False) (q1631 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q654 q66)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q654 (Oom.dot (Int.ofNat 1) q630 Oom.dotZ))) → False) (q1632 : Oom.Miss true q1404)
                                   (q1633 : Oom.Miss true q1406) (q1634 : Oom.Miss true q1407) (q1635 : Oom.Miss true q1607) => have q1637 := (fun (q1636 : Oom.Miss true q1630) => q1629 q1632 q1636 q1633 :); have q1649 := (fun
                                   (q1638 : Oom.Holds true q1630) => have q1644 := (Oom.fuse_pos _ _ _ _ _ _ q1643 rfl rfl rfl false _ q1634 q1638 :); have q1648 := (Oom.fuse_pos _ _ _ _ _ _ q1647 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) false _ q1635 q1638 :); (q1631 q1644 q1648 :) :); (Oom.pivot _ _ q1637 q1649 :)
                                 let q1652 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q675 q1405)
                                 have q1660 := Oom.fuse_right _ _ _ _ _ _ q1324 q933 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1661 := Oom.fuse_right _ _ _ _ _ _ q1660 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1662 := Oom.fuse_left _ _ _ _ _ _ q1661 q654 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1663 := Oom.fuse_cancel _ _ _ _ _ _ q1662 q675 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1664 := Oom.fuse_both _ _ _ _ _ _ q1663 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                 have q1666 := Oom.fuse_right _ _ _ _ _ _ q57 q933 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1667 := Oom.fuse_right _ _ _ _ _ _ q1666 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1668 := Oom.fuse_cancel _ _ _ _ _ _ q1667 q675 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1669 := Oom.fuse_both _ _ _ _ _ _ q1668 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q1672 := fun (q1651 : Oom.Miss true q1652 → Oom.Miss true q1404 → False) (q1653 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q675 (Oom.dot
                                   (Int.ofNat 1) q654 q678))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q675 Oom.dotZ)) → False) (q1654 : Oom.Miss true q1404) (q1655 : Oom.Miss true q1630)
                                   (q1656 : Oom.Miss true q1406) => have q1658 := (fun (q1657 : Oom.Miss true q1652) => q1651 q1657 q1654 :); have q1671 := (fun (q1659 : Oom.Holds true q1652) =>
                                   have q1665 := (Oom.fuse_pos _ _ _ _ _ _ q1664 rfl rfl rfl false _ q1655 q1659 :); have q1670 := (Oom.fuse_pos _ _ _ _ _ _ q1669 rfl rfl rfl false _ q1656 q1659 :); (q1653 q1665 q1670 :) :);
                                   (Oom.pivot _ _ q1658 q1671 :)
                                 have q1679 := Oom.fuse_left _ _ _ _ _ _ q1423 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1680 := Oom.fuse_right _ _ _ _ _ _ q1679 q675 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1681 := Oom.fuse_cancel _ _ _ _ _ _ q1680 q698 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1682 := Oom.fuse_both _ _ _ _ _ _ q1681 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1686 := fun (q1673 : Oom.Miss false q699 → False) (q1674 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q698 q1405)) → Oom.Miss true q1404 → False) (q1675 : Oom.Miss true q1652)
                                   (q1676 : Oom.Miss true q1404) => have q1684 := (fun (q1678 : Oom.Holds false q699) => have q1683 := (Oom.fuse_pos _ _ _ _ _ _ q1682 rfl rfl rfl true _ q1675 q1678 :); (q1674 q1683 q1676 :) :);
                                   (Oom.pivot _ _ (fun (q1677 : Oom.Miss false q699) => q1673 q1677) q1684 :)
                                 let q1688 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q714 q934)
                                 have q1694 := Oom.fuse_left _ _ _ _ _ _ q1666 (Oom.L (2 ^ shield 32)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1695 := Oom.fuse_left _ _ _ _ _ _ q1694 q698 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1696 := Oom.fuse_cancel _ _ _ _ _ _ q1695 q714 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1697 := Oom.fuse_both _ _ _ _ _ _ q1696 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1702 := fun (q1687 : Oom.Miss true q1688 → False) (q1689 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q714 (Oom.dot (Int.ofNat 1) q698 (Oom.dot (Int.ofNat 1) (Oom.L
                                   (2 ^ shield 32)) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q714 Oom.dotZ)) → False) (q1690 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                   (Int.ofNat 1) q698 q1405))) (q1691 : Oom.Miss true q1404) => have q1700 := (fun (q1693 : Oom.Holds true q1688) => have q1698 := (Oom.fuse_pos _ _ _ _ _ _ q1697 rfl rfl rfl false _ q1690 q1693 :);
                                   (q1689 q1698 (@Oom.fuse_pos _ _ _ _ q1688 q1404 (@Oom.fuse_both _ _ _ _ _ q934 (@Oom.fuse_cancel _ _ _ _ q934 q934 q1666 q714 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0)))
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1691 q1693) :) :); (Oom.pivot _ _ (fun (q1692 : Oom.Miss true q1688) => q1687 q1692) q1700 :)
                                 have q1708 := Oom.fuse_right _ _ _ _ _ _ q1423 q714 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1709 := Oom.fuse_cancel _ _ _ _ _ _ q1708 q731 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1710 := Oom.fuse_both _ _ _ _ _ _ q1709 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                 have q1714 := fun (q1703 : Oom.Miss false q733 → False) (q1704 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q731 q934)) → False) (q1705 : Oom.Miss true q1688) => have q1712 := (fun
                                   (q1707 : Oom.Holds false q733) => have q1711 := (Oom.fuse_pos _ _ _ _ _ _ q1710 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1705 q1707 :); (q1704 q1711 :) :);
                                   (Oom.pivot _ _ (fun (q1706 : Oom.Miss false q733) => q1703 q1706) q1712 :)
                                 let q1727 := Oom.dot (Int.ofNat 1) q338 q295
                                 let q1728 := Oom.dot (Int.negSucc 45) Oom.dotU q1727
                                 have q1738 := Oom.fuse_right _ _ _ _ _ _ q57 q290 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1739 := Oom.fuse_cancel _ _ _ _ _ _ q1738 q338 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1740 := Oom.fuse_both _ _ _ _ _ _ q1739 Oom.dotU (Int.negSucc 0) (Int.negSucc 45) (Int.negSucc 46) rfl
                                 have q1743 := Oom.fuse_right _ _ _ _ _ _ q1082 q290 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1744 := Oom.fuse_cancel _ _ _ _ _ _ q1743 q338 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1745 := Oom.fuse_both _ _ _ _ _ _ q1744 Oom.dotU (Int.negSucc 0) (Int.negSucc 45) (Int.negSucc 46) rfl
                                 have q1748 := Oom.fuse_right _ _ _ _ _ _ q1088 q290 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1749 := Oom.fuse_cancel _ _ _ _ _ _ q1748 q338 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1750 := Oom.fuse_both _ _ _ _ _ _ q1749 Oom.dotU (Int.negSucc 46) (Int.negSucc 45) (Int.negSucc 92) rfl
                                 have q1753 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 83)
                                 have q1754 := Oom.fuse_cancel _ _ _ _ _ _ q1753 q290 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1755 := Oom.fuse_cancel _ _ _ _ _ _ q1754 q338 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1756 := Oom.fuse_both _ _ _ _ _ _ q1755 Oom.dotU (Int.negSucc 36) (Int.negSucc 45) (Int.negSucc 0) rfl
                                 have q1758 := Oom.fuse_right _ _ _ _ _ _ q88 q290 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1759 := Oom.fuse_cancel _ _ _ _ _ _ q1758 q338 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1760 := Oom.fuse_both _ _ _ _ _ _ q1759 Oom.dotU (Int.negSucc 36) (Int.negSucc 45) (Int.negSucc 82) rfl
                                 have q1764 := fun (q1726 : Oom.Miss false q148 → Oom.Miss false q296 → Oom.Miss false q298 → Oom.Miss true q300 → Oom.Miss true q1728 → Oom.Miss true q302 → False)
                                   (q1729 : Oom.Miss false q148 → Oom.Miss false q343 → Oom.Miss false q345 → Oom.Miss true (Oom.dot (Int.negSucc 46) Oom.dotU q346) → Oom.Miss true (Oom.dot (Int.negSucc 36) Oom.dotU q348) → Oom.Miss true
                                   (Oom.dot (Int.negSucc 36) Oom.dotU q349) → False) (q1730 : Oom.Miss false q148) (q1731 : Oom.Miss false q296) (q1732 : Oom.Miss false q298) (q1733 : Oom.Miss true q300) (q1734 : Oom.Miss true q302) =>
                                   have q1736 := (fun (q1735 : Oom.Miss true q1728) => q1726 q1730 q1731 q1732 q1733 q1735 q1734 :); have q1741 := (Oom.weaken true false (Int.negSucc 46) (Int.negSucc 0) q295 rfl q1731 :);
                                   have q1746 := (Oom.weaken true false (Int.negSucc 46) (Int.negSucc 0) q297 rfl q1732 :); have q1751 := (Oom.weaken true true (Int.negSucc 92) (Int.negSucc 46) q299 rfl q1733 :);
                                   have q1761 := (Oom.weaken true true (Int.negSucc 82) (Int.negSucc 36) q301 rfl q1734 :); have q1763 := (fun (q1737 : Oom.Holds true q1728) =>
                                   have q1742 := (Oom.fuse_pos _ _ _ _ _ _ q1740 rfl rfl rfl false _ q1741 q1737 :); have q1747 := (Oom.fuse_pos _ _ _ _ _ _ q1745 rfl rfl rfl false _ q1746 q1737 :);
                                   have q1752 := (Oom.fuse_pos _ _ _ _ _ _ q1750 rfl rfl rfl true _ q1751 q1737 :); have q1757 := (Oom.fuse_pos _ _ _ _ _ _ q1756 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1737 :);
                                   have q1762 := (Oom.fuse_pos _ _ _ _ _ _ q1760 rfl rfl rfl true _ q1761 q1737 :); (q1729 q1730 q1742 q1747 q1752 q1757 q1762 :) :); (Oom.pivot _ _ q1736 q1763 :)
                                 have q1777 := Oom.fuse_left _ _ _ _ _ _ q1082 q290 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1778 := Oom.fuse_cancel _ _ _ _ _ _ q1777 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1779 := Oom.fuse_both _ _ _ _ _ _ q1778 Oom.dotU (Int.ofNat 31) (Int.negSucc 79) (Int.negSucc 48) rfl
                                 have q1781 := Oom.fuse_left _ _ _ _ _ _ q1088 q290 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1782 := Oom.fuse_cancel _ _ _ _ _ _ q1781 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1783 := Oom.fuse_both _ _ _ _ _ _ q1782 Oom.dotU (Int.ofNat 33) (Int.negSucc 79) (Int.negSucc 46) rfl
                                 have q1785 := Oom.fuse_left _ _ _ _ _ _ q57 q290 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1786 := Oom.fuse_left _ _ _ _ _ _ q1785 q338 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1787 := Oom.fuse_cancel _ _ _ _ _ _ q1786 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1788 := Oom.fuse_both _ _ _ _ _ _ q1787 Oom.dotU (Int.ofNat 34) (Int.negSucc 79) (Int.negSucc 45) rfl
                                 have q1790 := Oom.fuse_left _ _ _ _ _ _ q88 q290 (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1791 := Oom.fuse_cancel _ _ _ _ _ _ q1790 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1792 := Oom.fuse_both _ _ _ _ _ _ q1791 Oom.dotU (Int.ofNat 43) (Int.negSucc 79) (Int.negSucc 36) rfl
                                 have q1794 := Oom.fuse_cancel _ _ _ _ _ _ q29 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1795 := Oom.fuse_both _ _ _ _ _ _ q1794 Oom.dotU (Int.ofNat 43) (Int.negSucc 79) (Int.negSucc 0) rfl
                                 have q1798 := Oom.fuse_cancel _ _ _ _ _ _ q1785 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1799 := Oom.fuse_both _ _ _ _ _ _ q1798 Oom.dotU (Int.ofNat 34) (Int.negSucc 79) (Int.negSucc 45) rfl
                                 have q1803 := fun (q1765 : Oom.Miss false (Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ)) → False)
                                   (q1766 : Oom.Miss false q148 → Oom.Miss false q296 → Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false q298 → Oom.Miss true
                                   (Oom.dot (Int.ofNat 31) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q297)) → Oom.Miss true (Oom.dot (Int.ofNat 33) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                   (2 ^ shield 80)) q299)) → Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q1727)) → Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0)
                                   (Oom.L (2 ^ shield 80)) q295)) → Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q301)) → False) (q1767 : Oom.Miss false q148) (q1768 : Oom.Miss false q296)
                                   (q1769 : Oom.Miss false q298) (q1770 : Oom.Miss true q300) (q1771 : Oom.Miss true q1728) (q1772 : Oom.Miss true q302) => have q1774 := (fun (q1773 : Oom.Miss false (Oom.dot (Int.negSucc 79) Oom.dotU
                                   (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ))) => q1765 q1773 :); have q1776 := (Oom.weaken true false (Int.negSucc 48) (Int.negSucc 0) q297 rfl q1769 :); have q1797 := (Oom.weaken true false
                                   (Int.negSucc 45) (Int.negSucc 0) q295 rfl q1768 :); have q1802 := (fun (q1775 : Oom.Holds false (Oom.dot (Int.negSucc 79) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 80)) Oom.dotZ))) =>
                                   have q1780 := (Oom.fuse_pos _ _ _ _ _ _ q1779 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1776 q1775 :); have q1784 := (Oom.fuse_pos _ _ _ _ _ _ q1783 (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1770 q1775 :); have q1789 := (Oom.fuse_pos _ _ _ _ _ _ q1788 rfl rfl rfl true _ q1771 q1775 :); have q1793 := (Oom.fuse_pos _ _ _ _ _ _ q1792
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1772 q1775 :); have q1796 := (Oom.fuse_pos _ _ _ _ _ _ q1795 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _
                                   (Oom.miss_neg true (Int.negSucc 0) rfl) q1775 :); have q1800 := (Oom.fuse_pos _ _ _ _ _ _ q1799 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1797 q1775 :);
                                   (q1766 q1767 q1768 q1796 q1769 q1780 q1784 q1789 q1800 q1793 :) :); (Oom.pivot _ _ q1774 q1802 :)
                                 let q1805 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1111 q295)
                                 have q1819 := Oom.fuse_left _ _ _ _ _ _ q1743 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1820 := Oom.fuse_cancel _ _ _ _ _ _ q1819 q1111 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1821 := Oom.fuse_both _ _ _ _ _ _ q1820 Oom.dotU (Int.ofNat 31) (Int.ofNat 0) (Int.ofNat 31) (@Eq.refl ℤ (Int.ofNat 31))
                                 have q1823 := Oom.fuse_left _ _ _ _ _ _ q1748 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1824 := Oom.fuse_cancel _ _ _ _ _ _ q1823 q1111 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1825 := Oom.fuse_both _ _ _ _ _ _ q1824 Oom.dotU (Int.ofNat 33) (Int.ofNat 0) (Int.ofNat 33) (@Eq.refl ℤ (Int.ofNat 33))
                                 have q1827 := Oom.fuse_left _ _ _ _ _ _ q1738 q338 (Int.ofNat 1) (Int.ofNat 1) rfl
                                 have q1828 := Oom.fuse_left _ _ _ _ _ _ q1827 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1829 := Oom.fuse_cancel _ _ _ _ _ _ q1828 q1111 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1830 := Oom.fuse_both _ _ _ _ _ _ q1829 Oom.dotU (Int.ofNat 34) (Int.ofNat 0) (Int.ofNat 34) (@Eq.refl ℤ (Int.ofNat 34))
                                 have q1832 := Oom.fuse_cancel _ _ _ _ _ _ q57 q290 (Int.ofNat 1) (Int.negSucc 0) rfl
                                 have q1833 := Oom.fuse_left _ _ _ _ _ _ q1832 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1834 := Oom.fuse_cancel _ _ _ _ _ _ q1833 q1111 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1835 := Oom.fuse_both _ _ _ _ _ _ q1834 Oom.dotU (Int.ofNat 43) (Int.ofNat 0) (Int.ofNat 43) (@Eq.refl ℤ (Int.ofNat 43))
                                 have q1837 := Oom.fuse_left _ _ _ _ _ _ q1738 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1838 := Oom.fuse_cancel _ _ _ _ _ _ q1837 q1111 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1839 := Oom.fuse_both _ _ _ _ _ _ q1838 Oom.dotU (Int.ofNat 34) (Int.ofNat 0) (Int.ofNat 34) (@Eq.refl ℤ (Int.ofNat 34))
                                 have q1841 := Oom.fuse_left _ _ _ _ _ _ q1758 (Oom.L (2 ^ shield 80)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                 have q1842 := Oom.fuse_cancel _ _ _ _ _ _ q1841 q1111 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1843 := Oom.fuse_both _ _ _ _ _ _ q1842 Oom.dotU (Int.ofNat 43) (Int.ofNat 0) (Int.ofNat 43) (@Eq.refl ℤ (Int.ofNat 43))
                                 have q1845 := Oom.fuse_cancel _ _ _ _ _ _ q1738 q1111 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1846 := Oom.fuse_both _ _ _ _ _ _ q1845 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q1849 := Oom.fuse_cancel _ _ _ _ _ _ q1743 q1111 (Int.negSucc 0) (Int.ofNat 1) rfl
                                 have q1850 := Oom.fuse_both _ _ _ _ _ _ q1849 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                 have q1854 := fun (q1804 : Oom.Miss false q1805 → False) (q1806 : Oom.Miss false q148 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1114) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1111 q147)) → Oom.Miss true (Oom.dot (Int.ofNat 31) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q1111 q1115)) → Oom.Miss true (Oom.dot (Int.ofNat 33) Oom.dotU (Oom.dot (Int.negSucc 0) q1111 q1116)) → Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot
                                   (Int.negSucc 0) q1111 q1117)) → Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) q1111 q1118)) → Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0) q1111
                                   (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) q1111 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) (Oom.dot
                                   (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) → False) (q1807 : Oom.Miss false q148) (q1808 : Oom.Miss false q296) (q1809 : Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                   (2 ^ shield 80)) Oom.dotZ))) (q1810 : Oom.Miss false q298) (q1811 : Oom.Miss true (Oom.dot (Int.ofNat 31) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q297))) (q1812 : Oom.Miss true (Oom.dot
                                   (Int.ofNat 33) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q299))) (q1813 : Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q1727)))
                                   (q1814 : Oom.Miss true (Oom.dot (Int.ofNat 34) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 80)) q295))) (q1815 : Oom.Miss true (Oom.dot (Int.ofNat 43) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                   (2 ^ shield 80)) q301))) => have q1817 := (fun (q1816 : Oom.Miss false q1805) => q1804 q1816 :); have q1848 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 43) (Oom.dot (Int.negSucc 0) (Oom.L
                                   (2 ^ shield 80)) Oom.dotZ) rfl q1809 :); have q1853 := (fun (q1818 : Oom.Holds false q1805) => have q1822 := (Oom.fuse_pos _ _ _ _ _ _ q1821 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) true _ q1811 q1818 :); have q1826 := (Oom.fuse_pos _ _ _ _ _ _ q1825 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1812 q1818 :);
                                   have q1831 := (Oom.fuse_pos _ _ _ _ _ _ q1830 rfl rfl rfl true _ q1813 q1818 :); have q1836 := (Oom.fuse_pos _ _ _ _ _ _ q1835 rfl rfl rfl true _ q1809 q1818 :);
                                   have q1840 := (Oom.fuse_pos _ _ _ _ _ _ q1839 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1814 q1818 :); have q1844 := (Oom.fuse_pos _ _ _ _ _ _ q1843 (@Eq.refl Bool true)
                                   (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1815 q1818 :); have q1847 := (Oom.fuse_pos _ _ _ _ _ _ q1846 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1808 q1818 :);
                                   have q1851 := (Oom.fuse_pos _ _ _ _ _ _ q1850 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1810 q1818 :);
                                   (q1806 q1807 q1847 q1848 q1851 q1822 q1826 q1831 q1836 q1840 q1844 :) :); (Oom.pivot _ _ q1817 q1853 :)
                                 have q1855 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q3))
                                 have q1861 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                 have q1862 := fun (q1 : Nat.lt q5 q23) => have q936 := (fun (q932 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q731 q934))) => And.left (Oom.Laws.L_ltRow _ _ q1)
                                   (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q933 q731 _ q934 rfl) q932) :); have q1044 := (Oom.combine _ _ _ q744 q931 (Oom.FM.Forward.lift1 _ _ q936 q1043) :); have q1049 := (Oom.combine _ _ _ q712
                                   (@Oom.Laws.L_leRow q20 _ (@Oom.eq_le q20 _ rfl)) (Oom.combine _ _ _ q729 q1044 q1048) :); have q1055 := (Oom.combine _ _ _ q673 (Oom.combine _ _ _ q696 q1049 q1053) q1054 :);
                                   have q1058 := (Oom.combine _ _ _ q628 (Oom.combine _ _ _ q651 q1055 q1056) q1057 :); have q1059 := (Oom.combine _ _ _ q560 q578 (Oom.combine _ _ _ q594 q605 q1058) :); have q1064 := (Oom.combine _ _ _ q517
                                   (Oom.combine _ _ _ q539 q1059 q1063) (And.left (@Oom.Laws.L_add_up _ _ q15 rfl)) :); have q1065 := (Oom.combine _ _ _ q489 (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.C.two _))) q1064 :);
                                   have q1066 := (Oom.combine _ _ _ q429 q439 (Oom.combine _ _ _ q464 q465 q1065) :); have q1715 := (Oom.combine _ _ _ q1702 (Oom.combine _ _ _ q1714 q931 q936) q1048 :);
                                   have q1716 := (Oom.combine _ _ _ q1686 (@Oom.Laws.L_leRow q20 _ (@Oom.eq_le q20 _ rfl)) q1715 :); have q1717 := (Oom.combine _ _ _ q1650 (Oom.combine _ _ _ q1672 q1716 q1053) q1054 :);
                                   have q1718 := (Oom.combine _ _ _ q1605 (Oom.combine _ _ _ q1628 q1717 q1056) q1057 :); have q1719 := (Oom.combine _ _ _ q1569 q578 (Oom.combine _ _ _ q1583 q605 q1718) :);
                                   have q1720 := (Oom.combine _ _ _ q1529 (Oom.combine _ _ _ q1550 q1719 q1063) (And.left (@Oom.Laws.L_add_up _ _ q15 rfl)) :); have q1721 := (Oom.combine _ _ _ q1498 (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                                   (@Oom.C.two _))) q1720 :); have q1722 := (Oom.combine _ _ _ q1448 q439 (Oom.combine _ _ _ q1474 q465 q1721) :); have q1723 := (Oom.combine _ _ _ q1351 q977 (Oom.combine _ _ _ q1401 q949 q1722) :);
                                   have q1724 := (Oom.combine _ _ _ q1229 q1230 (Oom.combine _ _ _ q1297 q986 q1723) :); have q1725 := (Oom.combine _ _ _ q1109 q967 (Oom.combine _ _ _ q1170 q1171 q1724) :);
                                   have q1856 := (Oom.combine _ _ _ q1803 q967 (Oom.combine _ _ _ q1854 q1855 q1724) :); have q1857 := (Oom.combine _ _ _ q336 (Oom.combine _ _ _ q381 q1066 q1725) (Oom.combine _ _ _ q1764 q1856 q1725) :);
                                   have q1858 := (Oom.combine _ _ _ q224 (Oom.FM.Forward.lift3 _ _ _ _ q229 q275 q280 q288) q1857 :); have q1859 := (Oom.combine _ _ _ q142 (Oom.FM.Forward.lift2 _ _ _ q150 q201 q206) q1858 :);
                                   have q1860 := (Oom.combine _ _ _ q51 q62 (Oom.combine _ _ _ q99 q104 q1859) :); (Oom.combine _ _ _ q34 q1860 q1861 :)
                                 exact Nat.le_of_not_gt q1862)
  · intro p
    funext i
    simpa using deliver_batch a a.surjective serial serial_injective p.1
      (fun j => p.2 (b j)) (b.symm i)

end OAI.NumberTheory.HeckeWeil.Flats
